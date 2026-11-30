import Paper7.FinitePrecisionWordFlag
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Prod

/-! Elimination on a graph computes a full set of generators of a
dyadic saturation, including the kernel of the multiplication map. -/

namespace Paper7.BinaryElimination

open FinitePrecision
open scoped BigOperators

variable {A B:Type*} [AddCommGroup A] [AddCommGroup B]

theorem generated_map (φ:A→+B) (v:List A) : generated (v.map φ)=(generated v).map φ := by
  rw [generated,generated,AddMonoidHom.map_closure]
  apply congrArg AddSubgroup.closure
  ext x
  exact List.mem_map

def graphRows (φ:A→+B) (domain:List A) (v:List B) : List (B×A) :=
  domain.map (fun a=>(φ a,a)) ++ v.map (fun b=>(b,0))

def graphConstraint (φ:A→+B) (v:List B) : AddSubgroup (B×A) :=
  (generated v).comap (AddMonoidHom.fst B A - φ.comp (AddMonoidHom.snd B A))

theorem graph_exact (φ:A→+B) (domain:List A) (hd:generated domain=⊤) (v:List B) :
    generated (graphRows φ domain v)=graphConstraint φ v := by
  let M:=generated (graphRows φ domain v)
  let F:A→+(B×A):=φ.prod (AddMonoidHom.id A)
  let E:B→+(B×A):=(AddMonoidHom.id B).prod 0
  apply le_antisymm
  · apply (generated_le _ _).mpr
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨a,_,rfl⟩:=List.mem_map.mp h
      change φ a-φ a∈generated v;rw [sub_self];exact (generated v).zero_mem
    · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
      change b-φ 0∈generated v;rw [map_zero,sub_zero];exact in_generated hb
  · have hF : generated domain≤M.comap F := (generated_le _ _).mpr (fun a ha=>
      in_generated (List.mem_append_left _ (List.mem_map_of_mem ha)))
    have hE : generated v≤M.comap E := (generated_le _ _).mpr (fun b hb=>
      in_generated (List.mem_append_right _ (List.mem_map_of_mem hb)))
    rw [hd] at hF
    intro x hx
    change x.1-φ x.2∈generated v at hx
    have he:=M.add_mem (hE hx) (hF (AddSubgroup.mem_top x.2))
    rcases x with ⟨b,a⟩
    change (b-φ a+φ a,0+a)∈M at he
    simpa only [sub_add_cancel,zero_add] using he

def standard (n w:ℕ) : List (Table n w) := List.ofFn (fun i:Fin n=>Pi.single i 1)

theorem standard_generates (n w:ℕ) : generated (standard n w)=⊤ := by
  apply top_unique
  intro x _
  let M:=generated (standard n w)
  have hm (i:Fin n) : Pi.single i (1:Word w)∈M := in_generated (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hi (i:Fin n) : (Pi.single i (x i):Table n w)∈M := by
    have h:=M.nsmul_mem (hm i) (x i).val
    convert h using 1
    funext j
    by_cases e:i=j
    · subst j;simp [Pi.single_eq_same,nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne (Ne.symm e),Pi.smul_apply]
  rw [←Finset.univ_sum_single x]
  exact M.sum_mem (fun i _=>hi i)

def scalarDouble (n w a:ℕ) : Table n w→+Table n w :=
  AddMonoidHom.mulLeft (fun _=>(2:Word w)^(min a w))

theorem capped_scalar (w a:ℕ) : (2:Word w)^(min a w)=(2:Word w)^a := by
  by_cases h:a≤w
  · rw [min_eq_left h]
  · have hw:w≤a:=by omega
    have hz : (2:Word w)^w=0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w)
    rw [min_eq_right hw,hz]
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hw
    rw [pow_add,hz,zero_mul]

def finiteQuotients (n w a:ℕ) (v:List (Table n w)) : List (Table n w) :=
  let p:=AddMonoidHom.fst (Table n w) (Table n w)
  let g:=graphRows (scalarDouble n w a) (standard n w) v
  ((wordFlag p).eliminate g).rest.map Prod.snd

theorem graph_kernel_output (φ:A→+B) (domain:List A) (hd:generated domain=⊤)
    (v:List B) (t:Flag (B×A) ⊤ (AddMonoidHom.fst B A).ker) :
    generated ((t.eliminate (graphRows φ domain v)).rest.map Prod.snd)=(generated v).comap φ := by
  let q:=AddMonoidHom.snd B A
  change generated ((t.eliminate (graphRows φ domain v)).rest.map q)=_
  rw [generated_map,t.kernel_span _ le_top,graph_exact _ _ hd]
  ext y
  change (∃x:B×A,x∈_ ∧ q x=y) ↔ φ y∈generated v
  constructor
  · rintro ⟨⟨b,z⟩,⟨h,hp⟩,e⟩
    change b=0 at hp
    change z=y at e
    change b-φ z∈generated v at h
    subst b;subst z
    simpa only [zero_sub,AddSubgroup.neg_mem_iff] using h
  · intro h
    exact ⟨(0,y),⟨(by change 0-φ y∈generated v;rw [zero_sub];exact (generated v).neg_mem h),rfl⟩,rfl⟩

theorem finiteQuotients_correct (n w a:ℕ) (v:List (Table n w)) :
    generated (finiteQuotients n w a v)=(generated v).comap (scalarDouble n w a) :=
  graph_kernel_output _ _ (standard_generates n w) _ _

theorem Flag.rest_length {G:Type*} [AddCommGroup G] {K J:AddSubgroup G} (t:Flag G K J) (v:List G) :
    (t.eliminate v).rest.length=v.length+t.depth := by
  induction t generalizing v with
  | done=>simp [Flag.eliminate,Flag.depth]
  | step d t ih=>
    change (t.eliminate (d.residual v)).rest.length=v.length+(t.depth+1)
    rw [ih]
    simp [Level.residual,Nat.add_assoc,Nat.add_comm]

theorem finiteQuotients_length (n w a:ℕ) (v:List (Table n w)) :
    (finiteQuotients n w a v).length=n+v.length+n*w := by
  simp [finiteQuotients,Flag.rest_length,wordFlag_depth,graphRows,standard]

#print axioms graph_exact
#print axioms finiteQuotients_correct
#print axioms finiteQuotients_length

end Paper7.BinaryElimination
