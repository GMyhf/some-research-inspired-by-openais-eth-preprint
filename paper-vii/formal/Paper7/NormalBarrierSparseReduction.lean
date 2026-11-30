import Paper7.NormalBarrierSparseRecognition
import Paper7.NormalBarrierDegreeReduction

/-! UNSAT reduces to fixed ANF sparsity by actual fresh-variable gates.
Every original nonzero coefficient is copied to all fresh subsets. -/

namespace Paper7.NormalBarrier.SparseRecognition
open scoped BigOperators
open SharedCircuit TruthCNF TruthComposition
variable {V : Type} [Fintype V] [DecidableEq V]

def zeroPad (f : Finset V→F) (r : ℕ) (U : Finset (V⊕Fin r)) : F :=
  if U.toRight=∅ then f U.toLeft else 0

omit [Fintype V] [DecidableEq V] in
theorem zeroPad_anf (f : Finset V→F) (r : ℕ) (U : Finset (V⊕Fin r)) :
    anf (zeroPad f r) U=anf f U.toLeft := by
  unfold anf zeroPad
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun A _=>A.map (Function.Embedding.inl : V ↪ V⊕Fin r))
  · intro A hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.map_inl_subset_iff_subset_toLeft.mpr (Finset.mem_powerset.mp hA)),?_⟩
    simp only [←Finset.disjSum_empty,Finset.toRight_disjSum]
  · intro A _ B _ eq
    exact Finset.map_injective _ eq
  · intro T hT
    obtain ⟨sub,empty⟩:=Finset.mem_filter.mp hT
    refine ⟨T.toLeft,Finset.mem_powerset.mpr (Finset.toLeft_subset_toLeft (Finset.mem_powerset.mp sub)),?_⟩
    rw [←Finset.disjSum_empty]
    exact (Finset.eq_disjSum_iff.mpr ⟨rfl,empty⟩).symm
  · intro A _;simp only [←Finset.disjSum_empty,Finset.toLeft_disjSum]

theorem nonzero_many (f : Finset V→F) (r : ℕ) (nonzero : ∃X,f X≠0) :
    2^r≤(supportOf (anf (zeroPad f r))).card := by
  have some:∃A,anf f A≠0:=by
    by_contra! all
    obtain ⟨X,hX⟩:=nonzero
    have eq:=congrFun (DegreeRecognition.involution f) X
    have az:anf f=(fun _=>0):=funext all
    rw [az] at eq
    simp only [anf,Finset.sum_const_zero] at eq
    exact hX eq.symm
  obtain ⟨A,alive⟩:=some
  have bound:=Finset.card_le_card_of_injOn (fun B : Finset (Fin r)=>A.disjSum B)
    (s:=Finset.univ) (t:=supportOf (anf (zeroPad f r)))
    (fun B _=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [zeroPad_anf,Finset.toLeft_disjSum] using alive⟩)
    (fun B _ D _ eq=>by simpa only [Finset.toRight_disjSum] using congrArg Finset.toRight eq)
  simpa using bound

theorem zeroPad_low_iff (f : Finset V→F) (t r : ℕ) (large : t<2^r) :
    lowTerms t (zeroPad f r) ↔ ∀A,f A=0 := by
  constructor
  · intro low
    by_contra! nonzero
    exact (not_le_of_gt large) ((nonzero_many f r nonzero).trans low)
  · intro all
    have zero:anf (zeroPad f r)=fun _=>0:=by
      funext U
      rw [zeroPad_anf]
      simp [anf,all]
    simp [lowTerms,zero,supportOf]

def addZero {r : ℕ} (C : Circuit (V⊕Fin r)) (i : Fin r) : Circuit (V⊕Fin r) :=
  ⟨C.length+2,(C.body.push (.input (.inr i))).push (.binary (fun a b=>a && !b) C.output.succ 0),0⟩

omit [Fintype V] [DecidableEq V] in
theorem addZero_eval {r : ℕ} (C : Circuit (V⊕Fin r)) (i : Fin r) (x : V⊕Fin r→Bool) :
    (addZero C i).eval x=(C.eval x && !x (.inr i)) := rfl

def appendZero {r : ℕ} (C : Circuit (V⊕Fin r)) : List (Fin r)→Circuit (V⊕Fin r)
  | []=>C
  | i::is=>appendZero (addZero C i) is

omit [Fintype V] [DecidableEq V] in
theorem appendZero_eval {r : ℕ} (C : Circuit (V⊕Fin r)) (ids : List (Fin r))
    (x : V⊕Fin r→Bool) : (appendZero C ids).eval x=
      (C.eval x && ids.all (fun i=> !x (.inr i))) := by
  induction ids generalizing C with
  | nil=>simp [appendZero]
  | cons i ids ih=>simp only [appendZero,ih,addZero_eval,List.all_cons,Bool.and_assoc]

omit [Fintype V] [DecidableEq V] in
theorem appendZero_length {r : ℕ} (C : Circuit (V⊕Fin r)) (ids : List (Fin r)) :
    (appendZero C ids).length=C.length+2*ids.length := by
  induction ids generalizing C with
  | nil=>simp [appendZero]
  | cons i ids ih=>simp only [appendZero,ih,addZero,List.length_cons];omega

def sparseReduction (r : ℕ) (C : Circuit V) : Circuit (V⊕Fin r) :=
  appendZero ⟨C.length,QuadraticVerifier.SelectedSamples.renameProgram Sum.inl C.body,C.output⟩
    (List.finRange r)

omit [Fintype V] [DecidableEq V] in
theorem sparseReduction_length (r : ℕ) (C : Circuit V) :
    (sparseReduction r C).length=C.length+2*r := by simp [sparseReduction,appendZero_length]

omit [Fintype V] in
theorem sparseReduction_value (r : ℕ) (C : Circuit V) (U : Finset (V⊕Fin r)) :
    DegreeRecognition.evalSet (sparseReduction r C) U=zeroPad (DegreeRecognition.evalSet C) r U := by
  unfold DegreeRecognition.evalSet sparseReduction
  rw [appendZero_eval]
  have renamed :
      (⟨C.length,QuadraticVerifier.SelectedSamples.renameProgram Sum.inl C.body,C.output⟩ :
        Circuit (V⊕Fin r)).eval (fun i=>decide (i∈U))=
      C.eval (fun i=>decide (i∈U.toLeft)) := by
    unfold Circuit.eval
    rw [QuadraticVerifier.SelectedSamples.renameProgram_value]
    have input:(fun i=>decide (i∈U)) ∘ Sum.inl=(fun i=>decide (i∈U.toLeft)):=by
      funext i;simp
    rw [input]
  rw [renamed]
  have empty:((List.finRange r).all (fun i=> !decide (Sum.inr i∈U)))=
      decide (U.toRight=∅) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true,Finset.eq_empty_iff_forall_notMem]
  rw [empty]
  by_cases h:U.toRight=∅ <;> simp [zeroPad,h,QuadraticVerifier.GateRows.bit]

theorem sparseReduction_correct (t r : ℕ) (large : t<2^r) (C : Circuit V) :
    lowTerms t (DegreeRecognition.evalSet (sparseReduction r C)) ↔
      ∀ x : V→Bool,C.eval x=false := by
  have eq:DegreeRecognition.evalSet (sparseReduction r C)=zeroPad (DegreeRecognition.evalSet C) r:=
    funext (sparseReduction_value r C)
  rw [eq,zeroPad_low_iff _ t r large]
  constructor
  · intro all x
    let A:Finset V:=Finset.univ.filter fun i=>x i=true
    have input:(fun i=>decide (i∈A))=x:=by funext i;simp [A]
    have zero:=all A
    rw [DegreeRecognition.evalSet,input] at zero
    cases h:C.eval x <;> simp [QuadraticVerifier.GateRows.bit,h] at *
  · intro all A
    simp [DegreeRecognition.evalSet,all,QuadraticVerifier.GateRows.bit]

#print axioms nonzero_many
#print axioms zeroPad_low_iff
#print axioms sparseReduction_correct
end Paper7.NormalBarrier.SparseRecognition
