import Paper7.SharedCircuit
import Paper7.FinitePrecisionErrorRules

/-! A backward integer-precision pass on the actual shared register DAG.
Repeated references are combined by maximum, including a squared wire. -/

namespace Paper7.NumericalPrecision
open SharedCircuit

inductive Gate (I K : Type*) (n : ℕ) where
  | input (i : I)
  | constant (x : K)
  | add (i j : Fin n)
  | sub (i j : Fin n)
  | mul (i j : Fin n)
  | div (i j : Fin n) (valuation : ℤ)

variable {I K : Type*} {n : ℕ}

def Gate.value [Field K] (input : I→K) (g : Gate I K n) (old : Fin n→K) : K :=
  match g with
  | .input i=>input i
  | .constant x=>x
  | .add i j=>old i+old j
  | .sub i j=>old i-old j
  | .mul i j=>old i*old j
  | .div i j _=>old i/old j

def raise (base : Fin n→ℤ) (i : Fin n) (r : ℤ) : Fin n→ℤ :=
  fun j=>if j=i then max (base j) r else base j

theorem raise_base (base : Fin n→ℤ) (i j : Fin n) (r : ℤ) : base j≤raise base i r j := by
  simp only [raise];split_ifs <;> omega

theorem raise_at (base : Fin n→ℤ) (i : Fin n) (r : ℤ) : r≤raise base i r i := by simp [raise]

def Gate.request (g : Gate I K n) (lower : Fin n→ℤ) (R : ℤ) (base : Fin n→ℤ) : Fin n→ℤ :=
  match g with
  | .input _ | .constant _=>base
  | .add i j | .sub i j=>raise (raise base i R) j R
  | .mul i j=>raise (raise base i (R-lower j)) j (R-lower i)
  | .div i j s=>raise (raise base i (R+s)) j (max (s+1) (R+2*s-lower i))

def Gate.Adequate (g : Gate I K n) (lower need : Fin n→ℤ) (R : ℤ) : Prop :=
  match g with
  | .input _ | .constant _=>True
  | .add i j | .sub i j=>R≤need i ∧ R≤need j
  | .mul i j=>R-lower j≤need i ∧ R-lower i≤need j
  | .div i j s=>R+s≤need i ∧ max (s+1) (R+2*s-lower i)≤need j

theorem Gate.request_base (g : Gate I K n) (lower base : Fin n→ℤ) (R : ℤ) (i : Fin n) :
    base i≤g.request lower R base i := by
  cases g with
  | input _=>exact le_rfl
  | constant _=>exact le_rfl
  | add j k | sub j k | mul j k | div j k s=>
    exact (raise_base ..).trans (raise_base ..)

theorem Gate.request_adequate (g : Gate I K n) (lower base need : Fin n→ℤ) (R : ℤ)
    (dom : ∀i,g.request lower R base i≤need i) : g.Adequate lower need R := by
  cases g with
  | input _=>trivial
  | constant _=>trivial
  | add i j | sub i j | mul i j | div i j s=>
    exact ⟨((raise_at ..).trans (raise_base ..)).trans (dom i),(raise_at ..).trans (dom j)⟩

def budget : {n : ℕ}→Program (Gate I K) n→(Fin n→ℤ)→(Fin n→ℤ)→Fin n→ℤ
  | _,.empty,_,_=>Fin.elim0
  | _,.push p g,lower,base=>
    let R:=max (base 0) (lower 0)
    Fin.cases R (budget p (lower∘Fin.succ) (g.request (lower∘Fin.succ) R (base∘Fin.succ)))

theorem budget_base (p : Program (Gate I K) n) (lower base : Fin n→ℤ) (i : Fin n) :
    base i≤budget p lower base i := by
  induction p with
  | empty=>exact i.elim0
  | push p g ih=>
    refine Fin.cases ?_ (fun i=>?_) i
    · exact le_max_left ..
    · exact (g.request_base _ _ _ i).trans (ih _ _ i)

theorem budget_lower (p : Program (Gate I K) n) (lower base : Fin n→ℤ) (i : Fin n) :
    lower i≤budget p lower base i := by
  induction p with
  | empty=>exact i.elim0
  | push p g ih=>
    refine Fin.cases ?_ (fun i=>?_) i
    · exact le_max_right ..
    · exact ih _ _ i

def Admissible : {n : ℕ}→Program (Gate I K) n→(Fin n→ℤ)→(Fin n→ℤ)→Prop
  | _,.empty,_,_=>True
  | _,.push p g,lower,need=>
    Admissible p (lower∘Fin.succ) (need∘Fin.succ) ∧
      g.Adequate (lower∘Fin.succ) (need∘Fin.succ) (need 0)

theorem budget_admissible (p : Program (Gate I K) n) (lower base : Fin n→ℤ) :
    Admissible p lower (budget p lower base) := by
  induction p with
  | empty=>trivial
  | push p g ih=>
    refine ⟨ih _ _,?_⟩
    exact g.request_adequate _ _ _ _ (budget_base p _ _)

#print axioms budget_base
#print axioms budget_lower
#print axioms budget_admissible
end Paper7.NumericalPrecision
