import Paper7.NormalBarrierSparseWalsh
import Paper7.NormalBarrierExtension

/-! Instrument the actual inner and outer finite traversals. The
extension field size is chosen from the declared bound and w only. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceSlices
open QuadraticVerifier StatePath
open scoped BigOperators Classical
variable {A S:Type}

theorem counted_loop (L:List A) (f:S→A→S) (price:A→ℕ) (k:ℕ) (cost:∀a∈L,price a=k) (s:S) (n:ℕ) :
    L.foldl (fun r a=>(f r.1 a,r.2+price a)) (s,n)=(L.foldl f s,n+L.length*k) := by
  induction L generalizing s n with
  | nil=>simp
  | cons a L ih=>
    rw [List.foldl_cons,ih (fun b hb=>cost b (List.mem_cons_of_mem _ hb)),List.foldl_cons]
    rw [cost a (List.mem_cons_self ..),List.length_cons,Nat.add_mul,Nat.one_mul];congr 1;omega

variable (K:Type) [Field K] [Fintype K] [Algebra F K] {w r:ℕ}
variable (order:Fin (Fintype.card K)≃K)

def measuredRead (C:X w→Bool) (b:K) : ℕ×ℕ :=
  Stream.run order (fun a=>C (probe K b a)) (fun s v=>(Stream.bump s.1 v,s.2+1)) (0,0)

theorem measured_read (C:X w→Bool) (b:K) :
    measuredRead K order C b=(read K order C b,Fintype.card K) := by
  rw [measuredRead,read,Stream.run_eq,Stream.run_eq]
  apply Eq.trans (counted_loop _ Stream.bump (fun _=>1) 1 (fun _ _=>rfl) _ _)
  simp

def measured (C:X w→Bool) :=
  Stream.run order (measuredRead K order C) (fun s v=>(Stream.next s.1 v.1,s.2+v.2)) ((0,0),0)

theorem measured_count (C:X w→Bool) :
    (measured K order C).1.1=voted K order C ∧ (measured K order C).2=Fintype.card K^2 := by
  rw [measured,Stream.run_eq]
  have cost (u) (hu:u∈List.ofFn (fun i=>measuredRead K order C (order i))) : u.2=Fintype.card K := by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hu;rw [measured_read]
  rw [counted_loop _ (fun s v=>Stream.next s v.1) Prod.snd _ cost]
  simp only [List.length_ofFn,Nat.zero_add,pow_two,and_true]
  rw [voted,Stream.run_eq]
  simp_rw [measured_read]
  have same (L:List K) (s:ℕ×ℕ) :
      (L.map (fun b=>(read K order C b,Fintype.card K))).foldl (fun r v=>Stream.next r v.1) s=
      (L.map (read K order C)).foldl Stream.next s := by
    induction L generalizing s with
    | nil=>rfl
    | cons a l ih=>exact ih _
  simpa only [List.map_ofFn,Function.comp_def] using congrArg Prod.fst (same (List.ofFn order) (0,0))

variable (u:ℕ)
local instance : Fintype (Extension u) := Fintype.ofFinite _
def numbering : Fin (Fintype.card (Extension u))≃Extension u := (Fintype.equivFin _).symm

theorem precision : 2*u<Fintype.card (Extension u) ∧ Fintype.card (Extension u)≤4*(u+1) := by
  rw [←Nat.card_eq_fintype_card,field_size]
  exact ⟨room_for_weights u,field_candidate_space u⟩

def direct (r:ℕ) (C:X w→Bool) := let u:=(2^r-1)*(w-1); result (Extension u) (numbering u) C
def fromSpectrum (s:ℕ) (C:X w→Bool) := let u:=s*(w-1); result (Extension u) (numbering u) C

theorem hidden_family (C:X w→Bool) (cap:ℕ) (hw:0<w) (promise:
    ∃r≤cap,∃(L:X w→ₗ[F]X r),Function.Surjective L ∧ ∃g:X r→Bool,C=g ∘ L) : direct cap C=accepted C := by
  obtain ⟨r,bound,L,onto,g,factors⟩:=promise
  let u:=(2^cap-1)*(w-1)
  apply exact_count (Extension u) (numbering u) C L onto g factors hw
  have power:2^r≤2^cap:=Nat.pow_le_pow_right (by decide) bound
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right power 1))).trans_lt (precision u).1

theorem sparse_family (C:X w→Bool) (s:ℕ) (hw:0<w) (promise:(spectrum C).card≤s) :
    fromSpectrum s C=accepted C := sparse_exact _ _ _ hw s promise (precision _).1

theorem probe_budget (C:X w→Bool) :
    (measured (Extension u) (numbering u) C).2≤16*(u+1)^2 := by
  rw [(measured_count _ _ C).2]
  have le:=Nat.pow_le_pow_left (precision u).2 2
  nlinarith only [le]

end Paper7.NormalBarrier.TraceSlices
#print axioms Paper7.NormalBarrier.TraceSlices.hidden_family
#print axioms Paper7.NormalBarrier.TraceSlices.sparse_family
#print axioms Paper7.NormalBarrier.TraceSlices.probe_budget
