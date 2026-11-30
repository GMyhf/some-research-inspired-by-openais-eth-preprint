import Paper7.NormalBarrierDegreeRecognition
import Paper7.QuadraticVerifierSelectedSamples
import Mathlib.Data.Finset.Sum

/-! The source UNSAT reduction is an actual shared circuit with d+1
fresh inputs and two additional records per input. Its semantic degree
is at most d exactly when the original circuit is identically zero. -/

namespace Paper7.NormalBarrier.DegreeRecognition
open SharedCircuit TruthCNF TruthComposition
variable {V : Type} [Fintype V] [DecidableEq V]
open scoped BigOperators

def pad (f : Finset V→F) (r : ℕ) (U : Finset (V⊕Fin r)) : F :=
  if U.toRight=Finset.univ then f U.toLeft else 0

def fresh (V : Type) (r : ℕ) : Finset (V⊕Fin r) :=
  Finset.univ.map (Function.Embedding.inr : Fin r ↪ V⊕Fin r)

omit [Fintype V] in
theorem pad_face (f : Finset V→F) (r : ℕ) (A : Finset V) :
    face (pad f r) (fresh V r) (A.map .inl)=f A := by
  have sep:Disjoint (A.map (.inl : V ↪ V⊕Fin r)) (fresh V r):=
    Finset.disjoint_map_inl_map_inr A Finset.univ
  rw [face,Finset.sdiff_eq_self_of_disjoint sep]
  calc
    _ = ∑T∈(fresh V r).powerset,if T=fresh V r then f A else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      have left:T.toLeft=∅:=(Finset.subset_map_inr.mp (Finset.mem_powerset.mp hT)).1
      have full:T.toRight=Finset.univ ↔ T=fresh V r := by
        rw [fresh,←Finset.empty_disjSum,Finset.eq_disjSum_iff,left]
        simp
      simp only [pad,Finset.toLeft_union,Finset.toRight_union,←Finset.disjSum_empty,
        Finset.toLeft_disjSum,Finset.toRight_disjSum,left,Finset.empty_union,Finset.union_empty,full]
    _ = _:=by simp

theorem pad_low_iff (f : Finset V→F) (d : ℕ) :
    lowDegree d (pad f (d+1)) ↔ ∀ A,f A=0 := by
  constructor
  · intro low A
    have size:d<(fresh V (d+1)).card:=by simp [fresh]
    have zero:=low_faces (anf (pad f (d+1))) d low (fresh V (d+1)) (A.map .inl) size
    rw [involution,pad_face] at zero
    exact zero
  · intro all
    have eq:pad f (d+1)=fun _=>0:=by funext U;simp [pad,all]
    intro U _
    simp [eq,anf]

def evalSet (C : Circuit V) (A : Finset V) : F :=
  QuadraticVerifier.GateRows.bit (C.eval (fun i=>decide (i∈A)))

def addFresh {r : ℕ} (C : Circuit (V⊕Fin r)) (i : Fin r) : Circuit (V⊕Fin r) :=
  ⟨C.length+2,(C.body.push (.input (.inr i))).push (.binary (· && ·) C.output.succ 0),0⟩

omit [Fintype V] [DecidableEq V] in
theorem addFresh_eval {r : ℕ} (C : Circuit (V⊕Fin r)) (i : Fin r) (x : V⊕Fin r→Bool) :
    (addFresh C i).eval x=(C.eval x && x (.inr i)) := rfl

def appendFresh {r : ℕ} (C : Circuit (V⊕Fin r)) : List (Fin r)→Circuit (V⊕Fin r)
  | []=>C
  | i::is=>appendFresh (addFresh C i) is

omit [Fintype V] [DecidableEq V] in
theorem appendFresh_eval {r : ℕ} (C : Circuit (V⊕Fin r)) (ids : List (Fin r))
    (x : V⊕Fin r→Bool) : (appendFresh C ids).eval x=
      (C.eval x && ids.all (fun i=>x (.inr i))) := by
  induction ids generalizing C with
  | nil=>simp [appendFresh]
  | cons i ids ih=>simp only [appendFresh,ih,addFresh_eval,List.all_cons,Bool.and_assoc]

omit [Fintype V] [DecidableEq V] in
theorem appendFresh_length {r : ℕ} (C : Circuit (V⊕Fin r)) (ids : List (Fin r)) :
    (appendFresh C ids).length=C.length+2*ids.length := by
  induction ids generalizing C with
  | nil=>simp [appendFresh]
  | cons i ids ih=>simp only [appendFresh,ih,addFresh,List.length_cons];omega

def reduction (d : ℕ) (C : Circuit V) : Circuit (V⊕Fin (d+1)) :=
  appendFresh ⟨C.length,QuadraticVerifier.SelectedSamples.renameProgram Sum.inl C.body,C.output⟩
    (List.finRange (d+1))

omit [Fintype V] [DecidableEq V] in
theorem reduction_length (d : ℕ) (C : Circuit V) :
    (reduction d C).length=C.length+2*(d+1) := by simp [reduction,appendFresh_length]

omit [Fintype V] in
theorem reduction_value (d : ℕ) (C : Circuit V) (U : Finset (V⊕Fin (d+1))) :
    evalSet (reduction d C) U=pad (evalSet C) (d+1) U := by
  unfold evalSet reduction
  rw [appendFresh_eval]
  have renamed :
      (⟨C.length,QuadraticVerifier.SelectedSamples.renameProgram Sum.inl C.body,C.output⟩ :
        Circuit (V⊕Fin (d+1))).eval (fun i=>decide (i∈U))=
      C.eval (fun i=>decide (i∈U.toLeft)) := by
    unfold Circuit.eval
    rw [QuadraticVerifier.SelectedSamples.renameProgram_value]
    have input:(fun i=>decide (i∈U)) ∘ Sum.inl=(fun i=>decide (i∈U.toLeft)):=by
      funext i;simp
    rw [input]
  rw [renamed]
  have full:((List.finRange (d+1)).all (fun i=>decide (Sum.inr i∈U)))=
      decide (U.toRight=Finset.univ) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true,Finset.eq_univ_iff_forall]
  rw [full]
  by_cases h:U.toRight=Finset.univ <;> simp [pad,h,QuadraticVerifier.GateRows.bit]

theorem reduction_correct (d : ℕ) (C : Circuit V) :
    lowDegree d (evalSet (reduction d C)) ↔ ∀ x : V→Bool,C.eval x=false := by
  have eq:evalSet (reduction d C)=pad (evalSet C) (d+1):=funext (reduction_value d C)
  rw [eq,pad_low_iff]
  constructor
  · intro all x
    let A:Finset V:=Finset.univ.filter fun i=>x i=true
    have input:(fun i=>decide (i∈A))=x:=by funext i;simp [A]
    have zero:=all A
    rw [evalSet,input] at zero
    cases h:C.eval x <;> simp [QuadraticVerifier.GateRows.bit,h] at *
  · intro all A
    simp [evalSet,all,QuadraticVerifier.GateRows.bit]

#print axioms pad_low_iff
#print axioms reduction_length
#print axioms reduction_correct
end Paper7.NormalBarrier.DegreeRecognition
