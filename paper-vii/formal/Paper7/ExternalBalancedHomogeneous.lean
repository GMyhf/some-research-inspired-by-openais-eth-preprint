import Paper7.ExternalBalancedGateProfile

/-! A syntactic grade certificate reads only the leaves and the actual
predecessors used in the given circuit. A zero constant can carry any
formal degree, and cancellation leaves the assigned degree intact. -/

noncomputable section

namespace Paper7.BalancedFactors.Profiles.Syntactic

open SharedCircuit MvPolynomial
open scoped BigOperators

variable {I G K : Type} [Field K]

def gate (x : I → Poly G K) {n : ℕ} (old : Fin n → ℕ) (k : ℕ) : ArithGate I K n → Prop
  | .input a => (x a).IsHomogeneous k
  | .constant c => c = 0 ∨ k = 0
  | .add i j | .sub i j => old i = k ∧ old j = k
  | .mul i j => old i + old j = k
  | .oneMinus i => old i = 0 ∧ k = 0

def typed (x : I → Poly G K) : {n : ℕ} → SLP I K n → (Fin n → ℕ) → Prop
  | _,.empty,_ => True
  | _,.push P g,degree =>
    typed x P (fun i => degree i.succ) ∧ gate x (fun i => degree i.succ) (degree 0) g

theorem gate_value (x : I → Poly G K) {n : ℕ} (old : Fin n → Poly G K)
    (degree : Fin n → ℕ) (known : ∀ i, (old i).IsHomogeneous (degree i)) (k : ℕ)
    (g : ArithGate I K n) (valid : gate x degree k g) :
    (ArithGate.interpret x (g.mapConstants C) old).IsHomogeneous k := by
  cases g with
  | input a => exact valid
  | constant c =>
    rcases valid with rfl | rfl
    · change (C (0 : K) : Poly G K).IsHomogeneous k
      rw [map_zero]
      exact isHomogeneous_zero G K k
    · exact isHomogeneous_C G c
  | add i j =>
    exact (valid.1 ▸ known i).add (valid.2 ▸ known j)
  | sub i j =>
    exact (valid.1 ▸ known i).sub (valid.2 ▸ known j)
  | mul i j =>
    exact valid ▸ (known i).mul (known j)
  | oneMinus i =>
    obtain ⟨hi,rfl⟩ := valid
    exact (isHomogeneous_one G K).sub (hi ▸ known i)

theorem values_homogeneous (x : I → Poly G K) {n : ℕ} (P : SLP I K n) (degree : Fin n → ℕ)
    (valid : typed x P degree) : ∀ i, (values P x i).IsHomogeneous (degree i) := by
  induction P with
  | empty => intro i; exact i.elim0
  | @push n prev g ih =>
    intro i
    refine Fin.cases ?_ (fun j => ih (fun a => degree a.succ) valid.1 j) i
    exact gate_value x (values prev x) (fun j => degree j.succ) (ih _ valid.1) _ g valid.2

/-- Each explicit original gate or shared leaf contributes at most once
over all retained grades. The count is the original register count. -/
theorem total {d n : ℕ} (hd : 2 ≤ d) (P : SLP I K n) (x : I → Poly G K) (out : Fin n)
    (degree : Fin n → ℕ) (valid : typed x P degree) :
    ∑ j, Gates.count P x out hd j ≤ n :=
  Gates.homogeneous_total P x out hd degree (values_homogeneous x P degree valid)

#print axioms gate_value
#print axioms values_homogeneous
#print axioms total

end Paper7.BalancedFactors.Profiles.Syntactic
