import Paper7.NativeDfsArchiveLookup
import Paper7.NativeDfsRootDirect
import Paper7.NativeDfsPolynomialFiles
import Paper7.NativeDfsFileTerms
import Paper7.NativeBinaryWords

/- Source-level CP74 adapter. Not an audited replay until built against CP74.
The descriptor is a left-to-right lookup table; this layer consumes the
table from the actual Direct.Problem.ask request rather than running an oracle. -/
noncomputable section
namespace SharpETH.Fixed.NativeLookup
open Paper7 Paper7.NativeDfsActive Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def zeros (n : ℕ) : List Bool := List.replicate n false

theorem zeroTally {I : Type} {S : I → List Bool} {n : I → ℕ}
    (h : Prints S (fun i => tally (n i))) : Prints S (fun i => zeros (n i)) := by
  apply (h.then_ (substitute _ (fun _=>[false]))).congr
  intro i
  rw [←List.map_eq_flatMap,List.map_const']
  simp [tally,zeros]

theorem matSub {I : Type} (S : I → List Bool) (a b : I → ℕ)
    (ha : Prints S (fun i=>tally (a i))) (hb : Prints S (fun i=>tally (b i))) :
    Prints S (fun i=>tally (a i-b i)) := by
  let v : I → Fin 2 → ℕ := fun i=>![a i,b i]
  have measured (j : Fin 2) : Prints S (fun i=>tally (v i j)) := by
    fin_cases j
    · exact ha
    · exact hb
  exact Files.term S (by decide : 2 ≤ 252) v measured ((Term.var 0).minus (.var 1))

structure Request (B : ℕ) where
  p : ℕ
  id : List Bool
  bits : List Bool
  bankWidth : ℕ
  n : ℕ
  label : ℕ → Fin bankWidth → Bool
  value : ℕ → Bool
  padded_length : (id ++ bits ++ zeros (B-bits.length)).length = bankWidth

def words (r : Request B) : List Bool := r.id ++ r.bits ++ zeros (B-r.bits.length)
def key (r : Request B) (i : Fin r.bankWidth) : Bool :=
  (words r)[i.val]'(by rw [words,r.padded_length]; exact i.isLt)
def lookup (r : Request B) : Archive.Query :=
  ⟨r.bankWidth,r.n,key r,r.label,r.value⟩
def source (r : Request B) : List Bool :=
  Files.pair (Files.pair (tally (r.p-1)) (lookup r).bank) (Files.pair r.id r.bits)

theorem key_text (r : Request B) : List.ofFn (key r) = words r := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using r.padded_length.symm
  · intro i hi hj
    simp [key]

theorem stage (B : ℕ) : Prints (source (B:=B)) (fun r=>(lookup r).file) := by
  have src := copy (source (B:=B))
  have w : Prints source (fun r : Request B => r.bits) := src.second.second
  have c : Prints source (fun _ : Request B => tally B) := constant _ _
  have extra := zeroTally (matSub source (fun _ : Request B=>B) (fun r=>r.bits.length) c w.length_)
  apply (((src.second.first.append w).append extra).both src.first.second).congr
  intro r
  simp only [Archive.Query.file,key_text,lookup,words]

theorem polynomial (B : ℕ) :
    Computes (source (B:=B)) (fun r=>(lookup r).answer ++ zeros (r.p-1)) := by
  have tail := zeroTally (copy (source (B:=B))).first.first
  exact (((stage B).then_ (Archive.lookup.reindex lookup)).append tail).computes


abbrev Q := Paper7.NativeDfsLeaf.OwnerFile.Query
def requestBits (h : Direct.Problem) (a : Fin h.g.E → Bool)
    (i : Fin (h.g.V+h.g.H)) : List Bool := (Paper7.NativeDfsLeaf.OwnerFile.Query.mk h.geom a i).ports

structure BoundTable (B : ℕ) (h : Direct.Problem) where
  req : (a : Fin h.g.E → Bool) → Fin (h.g.V+h.g.H) → Request B
  request_eq : ∀ a i, source (req a i) = h.ask i (requestBits h a i)
  reply_eq : ∀ a i, (lookup (req a i)).answer ++ zeros ((req a i).p-1) =
    PermissionCoordinateInput.words h.g.p h.g.ell (h.entry i (requestBits h a i))
  cap : ℕ
  request_le : ∀ a i, (source (req a i)).length ≤ cap

/-- The machine is uniform across all bound descriptors. The contract includes
the same run time and visited-space bound via the CP74 physical lookup. -/
theorem actual_callback (B : ℕ) :
    ∃ D : Decider, ∃ d : Fin D.k, ∃ A e : ℕ,
      ∀ (h : Direct.Problem) (b : BoundTable B h),
        h.valid D d (A*(b.cap+1)^e) (A*(b.cap+1)^e) := by
  obtain ⟨D,d,A,e,exec⟩ := polynomial B
  refine ⟨D,d,A,e,?_⟩
  intro h b a i
  obtain ⟨t,ht,done_⟩ := exec (b.req a i)
  have pay := Nat.mul_le_mul_left A (Nat.pow_le_pow_left
    (Nat.add_le_add_right (b.request_le a i) 1) e)
  refine ⟨t,ht.trans pay,?_⟩
  change FileCall.Returns D d (Fields.word (h.ask i (requestBits h a i)))
    (Fields.word (PermissionCoordinateInput.words h.g.p h.g.ell (h.entry i (requestBits h a i)))) t _
  rw [← b.request_eq a i,← b.reply_eq a i]
  exact space_mono done_ pay
#print axioms stage
#print axioms polynomial
#print axioms actual_callback
end SharpETH.Fixed.NativeLookup




