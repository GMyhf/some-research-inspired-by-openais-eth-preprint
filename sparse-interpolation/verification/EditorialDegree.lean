import Degree

open Polynomial SharpDifference GrenetResidue
open scoped BigOperators

namespace GrenetEditorial

/-- The full product of forced factors fits the degree budget for either parity majority. -/
theorem forced_degree_budget (t : ℕ) (E : Fin (2*t) → ℕ) (hE : Function.Injective E) :
    let m := deficit t E
    m^2 ≤ m^2 + m*(m-1) ∧
      m^2 + m*(m-1) ≤ (liftPoly (normalized E)).natDegree ∧
      (liftPoly (normalized E)).natDegree ≤ (∑ i, E i) - (2*t).choose 2 := by
  dsimp only
  have hN : liftPoly (normalized E) ≠ 0 := by
    intro hz
    have h := lift_normalized_eval_zero E hE
    simp [hz] at h
  have lower := Polynomial.natDegree_le_of_dvd (allFactorsQ_dvd E hE) hN
  rw [allFactorsQ_natDegree] at lower
  have upper := natDegree_lift_normalized_bound E hE
  exact ⟨Nat.le_add_right _ _, lower, by omega⟩

#print axioms forced_degree_budget
end GrenetEditorial
