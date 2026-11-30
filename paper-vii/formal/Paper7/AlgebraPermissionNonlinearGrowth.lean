import Paper7.AlgebraPermissionGrowth
import Paper7.AlgebraPermissionMixedPrice

/-! Finite and asymptotic control-width consequences of the mixed nonlinear
source inequality. The decision loss, block count and polynomial width of
each block are charged separately. -/

namespace Paper7.PermissionNonlinearGrowth

open Finset
open scoped BigOperators

variable {J : Type} [Fintype J] {k r e t D : ℕ} (eta width deg : J→ℕ)

theorem budget (hr : 0 < r) (margin : ∀ j, e ≤ eta j) (sizes : ∀ j, width j ≤ t)
    (degrees : ∀ j, deg j ≤ D) (short : D ≤ k)
    (price : 1/(r:ℚ) ≤ ∑ j, ((width j + deg j).choose (deg j) : ℚ) * (1/(2:ℚ)^eta j)) :
    2^e ≤ r * Fintype.card J * 2^(D*Nat.clog 2 (t+k+1)) := by
  let E := D*Nat.clog 2 (t+k+1)
  have each (j : J) : (width j + deg j).choose (deg j) ≤ 2^E := by
    apply (PermissionGrowth.polynomial_log ((degrees j).trans short)).trans
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul (degrees j) (Nat.clog_mono_right 2 (by have := sizes j; omega))
  have h : (∑ j, ((width j + deg j).choose (deg j) : ℚ) * (1/(2:ℚ)^eta j)) ≤
      ∑ _j : J, (2:ℚ)^E * (1/(2:ℚ)^e) := by
    apply sum_le_sum
    intro j _
    apply mul_le_mul (by exact_mod_cast each j) _ (by positivity) (by positivity)
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by decide) (margin j)
  have H := price.trans h
  simp only [sum_const,card_univ,nsmul_eq_mul] at H
  have H' : 1 / (r:ℚ) ≤ (Fintype.card J * (2:ℚ)^E) / (2:ℚ)^e := by
    simpa only [div_eq_mul_inv,one_mul,mul_assoc] using H
  have pos : (0:ℚ) < r := by exact_mod_cast hr
  have H'' := (div_le_div_iff₀ pos (by positivity)).mp H'
  have final : (2:ℚ)^e ≤ r * Fintype.card J * (2:ℚ)^E := by
    simpa only [one_mul,mul_comm _ (r:ℚ),mul_assoc] using H''
  exact_mod_cast final

theorem logarithm (hr : 0 < r) (margin : ∀ j, e ≤ eta j) (sizes : ∀ j, width j ≤ t)
    (degrees : ∀ j, deg j ≤ D) (short : D ≤ k)
    (price : 1/(r:ℚ) ≤ ∑ j, ((width j + deg j).choose (deg j) : ℚ) * (1/(2:ℚ)^eta j)) :
    e ≤ Nat.clog 2 r + Nat.clog 2 (Fintype.card J) + D*Nat.clog 2 (t+k+1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add,pow_add]
  exact (budget eta width deg hr margin sizes degrees short price).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_pow_clog (by decide) r) (Nat.le_pow_clog (by decide) _)))

/-- If the number of blocks, block widths and decision loss use at most
a fixed multiple of log N bits, some control pays the resulting N/log² N bound. -/
theorem finite_control (N C H S L : ℕ) (rpos : 0 < r) (layout : N ≤ C*L*e)
    (counts : Nat.clog 2 r + Nat.clog 2 (Fintype.card J) ≤ H*L)
    (inputs : Nat.clog 2 (t+k+1) ≤ S*L)
    (margin : ∀ j, e ≤ eta j) (sizes : ∀ j, width j ≤ t)
    (degrees : ∀ j, deg j ≤ D) (short : D ≤ k)
    (price : 1/(r:ℚ) ≤ ∑ j, ((width j + deg j).choose (deg j) : ℚ) * (1/(2:ℚ)^eta j)) :
    N ≤ C*(H+S*D)*L^2 := by
  have eq := logarithm eta width deg rpos margin sizes degrees short price
  have h : e ≤ H*L + D*(S*L) := eq.trans (Nat.add_le_add counts (Nat.mul_le_mul_left _ inputs))
  exact layout.trans ((Nat.mul_le_mul_left _ h).trans_eq (by ring))

#print axioms budget
#print axioms logarithm
#print axioms finite_control

end Paper7.PermissionNonlinearGrowth
