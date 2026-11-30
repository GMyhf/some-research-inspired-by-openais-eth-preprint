import NativeHighTermMeaning

/-! A physically measured equality test for whole monomial supports.
It compares the actual masks, not cardinality or degree incidence.
Both masks use the identical reduced free-variable domain Fin n. -/
namespace SharpETH.Compact.NativeSupportEquality
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeHighTerm

structure Job where
  n : Nat
  a : Finset (Fin n)
  b : Finset (Fin n)

def Job.src (x : Job) := pair (mask x.a) (mask x.b)

private theorem zero (x : Job) :
    (mask (∅ : Finset (Fin x.n))) = List.replicate x.n false := by
  simp [mask,List.ofFn_eq_map,List.map_const']

private theorem complement {n : Nat} (a : Finset (Fin n)) :
    (mask a).flatMap (fun b=>[!b]) = mask (Finset.univ\a) := by
  rw [←List.map_eq_flatMap]
  apply List.ext_getElem
  · simp [mask]
  · intro i _ hi
    simp only [mask,List.getElem_map,List.getElem_ofFn,Finset.mem_sdiff,
      Finset.mem_univ,true_and]
    by_cases h : (⟨i,by simpa [mask] using hi⟩ : Fin n) ∈ a <;> simp [h]

private theorem misses_iff {n : Nat} (a b : Finset (Fin n)) :
    Disjoint a (Finset.univ\b) ↔ a⊆b := by
  rw [Finset.disjoint_left]
  constructor
  · intro no i h
    by_contra hn
    exact no h (by simp [hn])
  · intro yes i hi hm
    exact (Finset.mem_sdiff.mp hm).2 (yes hi)

theorem computes_subset : Computes Job.src (fun x=>[decide (x.a⊆x.b)]) := by
  let p := copy Job.src
  have z : Prints Job.src (fun x=>mask (∅ : Finset (Fin x.n))) := by
    apply (p.first.then_ (substitute (fun x : Job=>mask x.a) (fun _=>[false]))).congr
    intro x
    rw [zero,←List.map_eq_flatMap]
    simp [mask]
  have c := (p.second.then_ (substitute (fun x : Job=>mask x.b) (fun b=>[!b]))).congr
    (fun x=>complement x.b)
  let t := fun x : Job => Term.mk x.n ∅ (Finset.univ\x.b) x.a
  have prep : Prints Job.src (fun x=>(t x).job.source) := z.both (c.both p.first)
  have run := prep.computes.then_ (exact_term.reindex t)
  have first : Computes Job.src (fun x=>[decide (¬Disjoint x.a (Finset.univ\x.b))]) :=
    run.then_ (NativeDfsLeaf.MaskFile.takeBit (fun x : Job=>decide (¬Disjoint x.a (Finset.univ\x.b)))
      (fun x=>mask (x.a\∅))).computes
  apply (first.then_ (substitute (fun x : Job=>[decide (¬Disjoint x.a (Finset.univ\x.b))])
    (fun b=>[!b])).computes).congr
  intro x
  by_cases h : x.a⊆x.b <;> simp [misses_iff,h]

/-- Test equality of entire mutually aligned support masks, using the
same two physical bounded subset tests in opposite directions. -/
theorem computes_equal : Computes Job.src (fun x=>[decide (x.a=x.b)]) := by
  let p := copy Job.src
  let swap := fun x : Job=>Job.mk x.n x.b x.a
  have ab := computes_subset
  have ba := (p.second.both p.first).computes.then_ (computes_subset.reindex swap)
  have both := ab.both ba
  apply (both.then_ ((NativeDfsLeaf.MaskFile.choose (fst_ (fun x : Job=>[decide (x.a⊆x.b)])
    (fun x=>[decide (x.b⊆x.a)])) (snd_ _ _) (constant _ [false])).computes)).congr
  intro x
  by_cases l : x.a⊆x.b <;> by_cases r : x.b⊆x.a
  · simp [Finset.Subset.antisymm l r]
  · have ne: x.a≠x.b := by intro e;exact r (by simp [e])
    simp [l,r,ne]
  · have ne: x.a≠x.b := by intro e;exact l (by simp [e])
    simp [l,ne]
  · have ne: x.a≠x.b := by intro e;exact l (by simp [e])
    simp [l,ne]

/-- Exact primitive for one cancellation: equal masks erase both, and
different masks preserve both full framed supports in their original order.
In particular two constant monomials vanish, but the empty support is
never mistaken for the absence of a framed record. -/
def Job.cancel (x : Job) : List (Finset (Fin x.n)) :=
  if x.a=x.b then [] else [x.a,x.b]

def Job.cancelFile (x : Job) : List Bool :=
  SharpUpper.Canonical.serial (x.cancel.map mask)

theorem computes_cancel_pair : Computes Job.src Job.cancelFile := by
  let x := fun a : Job=>[decide (a.a=a.b)]
  let st := fun a : Job=>pair (x a) a.src
  have ready : Computes Job.src st := computes_equal.both (copy Job.src).computes
  let test : Prints st x := fst_ _ _
  let bodies : Prints st Job.src := snd_ _ _
  let left := bodies.first.both (constant st [])
  let right := bodies.second.both (constant st [])
  let ret := NativeDfsLeaf.MaskFile.choose test (constant st []) (left.append right)
  apply (ready.then_ ret.computes).congr
  intro a
  by_cases h : a.a=a.b <;> simp [Job.cancelFile,Job.cancel,SharpUpper.Canonical.serial,h]
  rfl

theorem canceled_pair_parity (x : Job) (A : Finset (Fin x.n)) :
    HighSubstitute.residue x.cancel A = HighSubstitute.residue [x.a,x.b] A := by
  have same : x.cancel=HighSubstitute.normalize [x.a,x.b] := by
    by_cases h : x.a=x.b <;> simp [Job.cancel,HighSubstitute.normalize,HighSubstitute.toggle,h]
  rw [same,HighSubstitute.normalize_residue]

#print axioms computes_cancel_pair
#print axioms canceled_pair_parity
#print axioms computes_subset
#print axioms computes_equal
end SharpETH.Compact.NativeSupportEquality



