import Paper7.FinitePrecisionFeaturePass

/-! Backward contexts by two direct row updates per binary record.
Full supports and overlaps are read from the materialized forward pass.
Shared and repeated operands accumulate the required unions. -/

namespace Paper7.FeaturePass

open SharedCircuit FeatureContexts
open scoped BigOperators

variable {B : Type} [Fintype B] [DecidableEq B]

def mergeCell (parent child support overlap : Bool) : Access Bool :=
  (Access.read parent).bind fun p=>(Access.read child).bind fun c=>
    (Access.read support).bind fun s=>(Access.read overlap).bind fun o=>
      Access.pure (c||((p&&s)||o))

def mergeRows {n : ℕ} (a b : Fin n) (F : PairBits B (n+1)) (d : Bits B (n+1)) : Access (Bits B n) :=
  let fill (i : Fin n) := Access.row 1 (fun z=>mergeCell (d 0 z) (d i.succ z) (F.support i.succ z) (F.overlap 0 z))
  (fill a).bind fun x=>(fill b).bind fun y=>
    Access.pure (Function.update (Function.update (fun i=>d i.succ) a x) b y)

def backwardStep {n : ℕ} (g : Gate B n) (F : PairBits B (n+1)) (d : Bits B (n+1)) : Access (Bits B n) :=
  match g with
  | .constant | .input _ => Access.pure (fun i=>d i.succ)
  | .affine a b | .bilinear a b => mergeRows a b F d

omit [DecidableEq B] in
theorem backwardStep_bound {n : ℕ} (g : Gate B n) (F : PairBits B (n+1)) (d : Bits B (n+1)) :
    (backwardStep g F d).touches≤10*Fintype.card B := by
  cases g <;> simp [backwardStep,mergeRows,mergeCell,Access.bind,Access.read,Access.pure,Access.row] <;> omega

omit [Fintype B] in
theorem tail_encodes {n : ℕ} (p : Program (Gate B) n) (g : Gate B n)
    (F : PairBits B (n+1)) (hf : encodes (.push p g) F) : encodes p F.tail :=
  ⟨fun i z=>hf.1 i.succ z,fun i z=>hf.2 i.succ z⟩

theorem backwardStep_correct {n : ℕ} (p : Program (Gate B) n) (g : Gate B n)
    (F : PairBits B (n+1)) (hf : encodes (.push p g) F) (d : Bits B (n+1))
    (D : Fin (n+1)→Finset B) (hd : ∀i z,d i z=decide (z∈D i)) (i : Fin n) (z : B) :
    (backwardStep g F d).value i z=decide (z∈propagate g (supports p) D i) := by
  have hs (j : Fin n) : F.support j.succ z=decide (z∈supports p j) := hf.1 j.succ z
  have ho : F.overlap 0 z=decide (z∈g.overlap (supports p)) := hf.2 0 z
  cases g with
  | constant | input =>
    simp [backwardStep,Access.pure,propagate,Gate.edge,Gate.parents,hd]
  | affine a b | bilinear a b =>
    by_cases ha : i=a <;> by_cases hb : i=b <;>
      simp [backwardStep,mergeRows,mergeCell,Access.bind,Access.read,Access.pure,Access.row,propagate,
        Gate.edge,Gate.parents,hs,ho,hd,Function.update_apply,ha,hb] <;> split_ifs <;> simp_all

def backward : {n : ℕ}→Program (Gate B) n→PairBits B n→Bits B n→Access (Bits B n)
  | _,.empty,_,_ => Access.pure Fin.elim0
  | _,.push p g,F,d => (backwardStep g F d).bind fun old=>
    (backward p F.tail old).bind fun result=>Access.pure (Fin.cases (d 0) result)

omit [DecidableEq B] in
theorem backward_bound {n : ℕ} (p : Program (Gate B) n) (F : PairBits B n) (d : Bits B n) :
    (backward p F d).touches≤10*Fintype.card B*n := by
  induction p with
  | empty => simp [backward,Access.pure]
  | push p g ih =>
    have hs := backwardStep_bound g F d
    have hb := ih F.tail (backwardStep g F d).value
    change (backwardStep g F d).touches+((backward p F.tail (backwardStep g F d).value).touches+0)≤_
    nlinarith

theorem backward_correct {n : ℕ} (p : Program (Gate B) n) (F : PairBits B n) (hf : encodes p F)
    (d : Bits B n) (D : Fin n→Finset B) (hd : ∀i z,d i z=decide (z∈D i)) (i : Fin n) (z : B) :
    (backward p F d).value i z=decide (z∈contexts p D i) := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    refine Fin.cases (hd 0 z) (fun j=>?_) i
    exact ih F.tail (tail_encodes p g F hf) (backwardStep g F d).value
      (propagate g (supports p) D) (backwardStep_correct p g F hf d D hd) j

def initial (n : ℕ) : Access (Bits B n) :=
  (Access.row 1 (fun _ : Fin n×B=>Access.pure false)).bind fun cells=>Access.pure fun i z=>cells (i,z)

def prepare {n : ℕ} (p : Program (Gate B) n) : Access (PairBits B n×Bits B n) :=
  (forward p).bind fun F=>(initial n).bind fun d=>(backward p F d).bind fun C=>Access.pure (F,C)

theorem prepare_correct {n : ℕ} (p : Program (Gate B) n) :
    encodes p (prepare p).value.1 ∧
      ∀i z,(prepare p).value.2 i z=decide (z∈emptyContexts p i) := by
  refine ⟨forward_correct p,fun i z=>?_⟩
  exact backward_correct p _ (forward_correct p) _ _ (fun i z=>by simp [initial,Access.bind,Access.row,Access.pure]) i z

theorem prepare_bound {n : ℕ} (p : Program (Gate B) n) :
    (prepare p).touches≤15*Fintype.card B*n := by
  have hf := forward_bound p
  have hb := backward_bound p (forward p).value (initial n).value
  have hi : (initial (B:=B) n).touches=n*Fintype.card B := by simp [initial,Access.bind,Access.row,Access.pure]
  change (forward p).touches+((initial (B:=B) n).touches+((backward p (forward p).value (initial n).value).touches+0))≤_
  nlinarith

#print axioms prepare_correct
#print axioms prepare_bound

end Paper7.FeaturePass
