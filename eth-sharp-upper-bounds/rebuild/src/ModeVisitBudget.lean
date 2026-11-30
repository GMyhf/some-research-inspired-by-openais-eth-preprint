import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

set_option autoImplicit false
namespace SharpETH.ModeBudget

/-- The rectangular scan is affordable even when many of its vectors are
    rejected. This bound charges all vectors, not just the admissible ones. -/
theorem rectangular_visits (J K : Nat) :
    (K + 1) ^ (J * J) ≤ 2 ^ (Nat.clog 2 (K + 1) * (J * J)) := by
  rw [pow_mul 2 (Nat.clog 2 (K + 1)) (J * J)]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) (K + 1)) _

/-- Charge preflight for every visited vector, and contraction only for vectors
    admitted by the actual filter. A single pointwise upper envelope suffices;
    no uniformity of the actual contraction clock is asserted. -/
theorem charged_scan {ι : Type} [DecidableEq ι] (visited accepted : Finset ι)
    (subset : accepted ⊆ visited) (prep run : ι → Nat) (P R : Nat)
    (hp : ∀ i ∈ visited, prep i ≤ P) (hr : ∀ i ∈ accepted, run i ≤ R) :
    (∑ i ∈ visited, prep i) + (∑ i ∈ accepted, run i) ≤
      visited.card * (P + R) := by
  have h1 : (∑ i ∈ visited, prep i) ≤ visited.card * P := by
    simpa using (Finset.sum_le_sum hp : (∑ i ∈ visited, prep i) ≤ ∑ _i ∈ visited, P)
  have h2 : (∑ i ∈ accepted, run i) ≤ accepted.card * R := by
    simpa using (Finset.sum_le_sum hr : (∑ i ∈ accepted, run i) ≤ ∑ _i ∈ accepted, R)
  rw [Nat.mul_add]
  exact Nat.add_le_add h1 (h2.trans (Nat.mul_le_mul_right R (Finset.card_le_card subset)))

/-- Numerical final composition after a same-run call theorem provides the
    two sums. No physical caller, memory bound or admissibility is inferred. -/
theorem rate_of_counted_scan (J K e leaf poly : Nat)
    (hlog : Nat.clog 2 (K + 1) * (J * J) ≤ e) :
    (K + 1) ^ (J * J) * (poly * 2 ^ leaf) ≤ poly * 2 ^ (e + leaf) := by
  calc
    _ ≤ 2 ^ e * (poly * 2 ^ leaf) :=
      Nat.mul_le_mul_right _ ((rectangular_visits J K).trans (Nat.pow_le_pow_right (by decide) hlog))
    _ = _ := by rw [pow_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ e) poly, Nat.mul_assoc]

#print axioms rectangular_visits
#print axioms charged_scan
#print axioms rate_of_counted_scan

end SharpETH.ModeBudget



