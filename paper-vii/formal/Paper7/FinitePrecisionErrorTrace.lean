import Paper7.FinitePrecisionErrorBudget

/-! Numerical forward induction on the actual rounded shared trace,
using the computed backward maximum requirements. Control is frozen
once: no equality of exact and stored branch predicates is assumed. -/

namespace Paper7.NumericalPrecision
open SharedCircuit
variable {I K : Type*} [Field K] {n : ℕ}

def Gate.Data (g : Gate I K n) (v : Val (K:=K)) (R : ℤ)
    (exactInput storedInput : I→K) (exact : Fin n→K) : Prop :=
  match g with
  | .input i=>Error v R (storedInput i) (exactInput i)
  | .div _ j s=>v (exact j)=(s:WithTop ℤ)
  | _=>True

theorem Gate.value_correct (g : Gate I K n) (v : Val (K:=K))
    (lower need : Fin n→ℤ) (R : ℤ) (exactInput storedInput : I→K) (exact stored : Fin n→K)
    (low : ∀i,At v (lower i) (exact i)) (floor : ∀i,lower i≤need i)
    (accuracy : ∀i,Error v (need i) (stored i) (exact i))
    (adequate : g.Adequate lower need R) (data : g.Data v R exactInput storedInput exact) :
    Error v R (g.value storedInput stored) (g.value exactInput exact) := by
  cases g with
  | input i=>exact data
  | constant x=>exact error_refl v R x
  | add i j=>exact error_mono v (le_min adequate.1 adequate.2) (add_error v (accuracy i) (accuracy j))
  | sub i j=>exact error_mono v (le_min adequate.1 adequate.2) (sub_error v (accuracy i) (accuracy j))
  | mul i j=>
    obtain ⟨a,b⟩:=adequate
    exact error_mono v (le_min (by omega) (by omega))
      (mul_error v (accuracy i) (accuracy j) (low i) (low j) (floor j))
  | div i j s=>
    obtain ⟨a,b⟩:=adequate
    have strict:s<need j:=(lt_add_one s).trans_le ((le_max_left ..).trans b)
    exact error_mono v (le_min (by omega) (by have e: R+2*s-lower i≤need j:=(le_max_right ..).trans b;omega))
      (div_error v (accuracy i) (accuracy j) (low i) data strict)

def stored (p : Program (Gate I K) n) (input : I→K) (round : ℕ→K→K) : Fin n→K :=
  p.run (fun {k} g old=>round k (g.value input old))

def Data : {n : ℕ}→Program (Gate I K) n→Val (K:=K)→(Fin n→ℤ)→(I→K)→(I→K)→(ℕ→K→K)→Prop
  | _,.empty,_,_,_,_,_=>True
  | k+1,.push p g,v,need,x,xh,round=>
    Data p v (need∘Fin.succ) x xh round ∧
    g.Data v (need 0) x xh (p.run (Gate.value x)) ∧
    Error v (need 0) (round k (g.value xh (stored p xh round))) (g.value xh (stored p xh round))

theorem run_correct (p : Program (Gate I K) n) (v : Val (K:=K))
    (lower need : Fin n→ℤ) (x xh : I→K) (round : ℕ→K→K)
    (low : ∀i,At v (lower i) (p.run (Gate.value x) i)) (floor : ∀i,lower i≤need i)
    (adequate : Admissible p lower need) (data : Data p v need x xh round) :
    ∀i,Error v (need i) (stored p xh round i) (p.run (Gate.value x) i) := by
  induction p with
  | empty=>intro i;exact i.elim0
  | push p g ih=>
    have previous:=ih (lower∘Fin.succ) (need∘Fin.succ)
      (fun i=>low i.succ) (fun i=>floor i.succ) adequate.1 data.1
    intro i
    refine Fin.cases ?_ (fun i=>previous i) i
    have raw:=g.value_correct v (lower∘Fin.succ) (need∘Fin.succ) (need 0) x xh _ _
      (fun i=>low i.succ) (fun i=>floor i.succ) previous adequate.2 data.2.1
    exact error_trans v data.2.2 raw

theorem computed_trace (p : Program (Gate I K) n) (v : Val (K:=K))
    (lower desired : Fin n→ℤ) (x xh : I→K) (round : ℕ→K→K)
    (low : ∀i,At v (lower i) (p.run (Gate.value x) i))
    (data : Data p v (budget p lower desired) x xh round) :
    ∀i,Error v (desired i) (stored p xh round i) (p.run (Gate.value x) i) := by
  have certified:=run_correct p v lower (budget p lower desired) x xh round low
    (budget_lower p lower desired) (budget_admissible p lower desired) data
  exact fun i=>error_mono v (budget_base p lower desired i) (certified i)

#print axioms Gate.value_correct
#print axioms run_correct
#print axioms computed_trace
end Paper7.NumericalPrecision
