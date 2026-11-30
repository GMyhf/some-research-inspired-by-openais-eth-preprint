import Paper7.UniversalRow
import Paper7.TruthCollections
import Mathlib.Tactic.Ring

set_option maxHeartbeats 1400000

/-! The universal evaluator shares every earlier gate value. Its two
new outputs at each stage are the decoded value and accumulated validity. -/

namespace Paper7.UniversalExecution

open SharedCircuit TruthComposition BooleanExpressions TruthInlining UniversalCodec

structure State (I : Type) (n : ℕ) where
  length : ℕ
  body : Program (TruthCNF.Gate I) length
  values : Fin n → Fin length
  valid : Fin length

def initial (I : Type) : State I 0 := ⟨1,.push .empty (.constant true),Fin.elim0,0⟩

variable {I : Type} {s n : ℕ}

def wiring (p : State I n) (desc : Fin (width s) → I) (data : Fin s → I) :
    UniversalRow.Input s n → I ⊕ Fin p.length :=
  Sum.elim (fun j => .inl (desc j))
    (Sum.elim (fun i => .inl (data i)) (fun i => .inr (p.values i)))

def valueMacro (p : State I n) (desc : Fin (width s) → I) (data : Fin s → I) :
    Circuit (I ⊕ Fin p.length) :=
  ofExpr ((UniversalRow.output s n).map (wiring p desc data))

def validMacro (p : State I n) (desc : Fin (width s) → I) (data : Fin s → I) :
    Circuit (I ⊕ Fin p.length) :=
  ofExpr (.and (.input (.inr p.valid)) ((UniversalRow.valid s n).map (wiring p desc data)))

def stage (p : State I n) (desc : Fin (width s) → I) (data : Fin s → I) :
    TruthInlining.Bundle (I ⊕ Fin p.length) 2 :=
  TruthInlining.bundle 2 (fun j => if j.val=0 then valueMacro p desc data else validMacro p desc data)

def advance (p : State I n) (desc : Fin (width s) → I) (data : Fin s → I) : State I (n+1) :=
  let q := stage p desc data
  let a := expand p.body id q.body
  ⟨a.length,a.body,Fin.cases (a.fresh (q.outputs 0)) (fun i => a.old (p.values i)),
    a.fresh (q.outputs 1)⟩

def values (p : State I n) (x : I → Bool) : Fin n → Bool :=
  fun i => p.body.run (TruthCNF.Gate.value x) (p.values i)

def validity (p : State I n) (x : I → Bool) : Bool :=
  p.body.run (TruthCNF.Gate.value x) p.valid

theorem wiring_value (p : State I n) (desc : Fin (width s) → I) (data : Fin s → I)
    (x : I → Bool) :
    (Sum.elim x (p.body.run (TruthCNF.Gate.value x))) ∘ wiring p desc data=
      Sum.elim (x ∘ desc) (Sum.elim (x ∘ data) (values p x)) := by
  funext i
  rcases i with i | (i | i) <;> rfl

theorem advanced (p : State I n) (desc : Fin (width s) → I) (data : Fin s → I)
    (x : I → Bool) :
    values (advance p desc data) x=Fin.cons
      ((UniversalRow.output s n).eval (Sum.elim (x ∘ desc) (Sum.elim (x ∘ data) (values p x))))
      (values p x) ∧
    validity (advance p desc data) x=(validity p x &&
      (UniversalRow.valid s n).eval (Sum.elim (x ∘ desc) (Sum.elim (x ∘ data) (values p x)))) := by
  let q := stage p desc data
  have hh := expand_correct p.body id q.body x
  have hv (i : Fin 2) :
      (advance p desc data).body.run (TruthCNF.Gate.value x)
        ((expand p.body id q.body).fresh (q.outputs i))=
      (if i.val=0 then valueMacro p desc data else validMacro p desc data).eval
        (Sum.elim x (p.body.run (TruthCNF.Gate.value x))) := by
    exact (hh.2 _).trans (bundle_correct 2 _ _ i)
  constructor
  · funext i
    refine Fin.cases ?_ (fun j => hh.1 (p.values j)) i
    change (advance p desc data).body.run (TruthCNF.Gate.value x)
      ((expand p.body id q.body).fresh (q.outputs 0))=_
    rw [hv]
    simp only [Fin.val_zero,reduceIte,valueMacro,ofExpr_eval,Expr.eval_map,wiring_value,Fin.cons_zero]
  · change (advance p desc data).body.run (TruthCNF.Gate.value x)
      ((expand p.body id q.body).fresh (q.outputs 1))=_
    rw [hv]
    simp only [Fin.val_one,Nat.one_ne_zero,reduceIte,validMacro,ofExpr_eval]
    simp only [Expr.eval,Expr.eval_map,wiring_value,validity]
    rfl

theorem advance_cost (p : State I n) (desc : Fin (width s) → I) (data : Fin s → I) :
    (advance p desc data).length≤p.length+(2+s+n^2)*(8*width s+15)+5 := by
  have ho := UniversalRow.output_cost s n
  have hv := UniversalRow.valid_cost s n
  simp only [advance,expand_length,stage,bundle_length,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,Nat.one_ne_zero,reduceIte,
    valueMacro,validMacro,ofExpr_length,Expr.charge_map,Expr.charge]
  calc
    _≤p.length+((2+s+n^2)*(4*width s+11)+1)+((2+s+n^2)*(4*width s+4)+4) := by omega
    _=_ := by ring

abbrev Input (s : ℕ) := (Fin (s+1)×Fin (width s)) ⊕ Fin s

def build (s : ℕ) : (n : ℕ) → n≤s → State (Input s) n
  | 0, _ => initial _
  | n+1, hn =>
    advance (build s n (by omega)) (fun j => .inl (⟨n,by omega⟩,j)) Sum.inr

theorem build_cost (s n : ℕ) (hn : n≤s) :
    (build s n hn).length≤1+n*((2+s+s^2)*(8*width s+15)+5) := by
  induction n with
  | zero => simp [build,initial]
  | succ n ih =>
    have hns : n≤s := by omega
    have hp := ih hns
    have hs := advance_cost (build s n hns) (fun j => Sum.inl (⟨n,by omega⟩,j)) Sum.inr
    have hm : (2+s+n^2)*(8*width s+15)≤(2+s+s^2)*(8*width s+15) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.pow_le_pow_left hns 2) _)
    change (advance (build s n hns) (fun j => Sum.inl (⟨n,by omega⟩,j)) Sum.inr).length≤_
    rw [Nat.succ_mul]
    omega

#print axioms advanced
#print axioms advance_cost
#print axioms build_cost

end Paper7.UniversalExecution
