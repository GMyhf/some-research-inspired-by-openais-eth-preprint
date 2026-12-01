import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SharpETH.Crosswalk

/-- A linear simulation charge and a polynomial setup/finish charge do not
change a nonnegative exponential rate when the base size is at least one. -/
theorem affine_time_absorption (x A C D e t s : ℝ) (p d : Nat)
    (hx : 1 ≤ x) (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ e)
    (ht : t ≤ A * x ^ p * (2 : ℝ) ^ e)
    (hs : s ≤ C * t + D * x ^ d) :
    s ≤ (C * A + D) * x ^ (p + d) * (2 : ℝ) ^ e := by
  have hp : x ^ p ≤ x ^ (p + d) :=
    pow_le_pow_right₀ hx (Nat.le_add_right _ _)
  have hd : x ^ d ≤ x ^ (p + d) :=
    pow_le_pow_right₀ hx (Nat.le_add_left _ _)
  have hpow : 0 ≤ x ^ (p + d) := pow_nonneg (by linarith) _
  have hExp : 1 ≤ (2 : ℝ) ^ e := Real.one_le_rpow (by norm_num) he
  have hExp0 : 0 ≤ (2 : ℝ) ^ e := by linarith
  calc
    s ≤ C * (A * x ^ p * (2 : ℝ) ^ e) + D * x ^ d :=
      hs.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht hC) _)
    _ ≤ C * (A * x ^ (p + d) * (2 : ℝ) ^ e) + D * (x ^ (p + d) * (2 : ℝ) ^ e) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA) hExp0) hC
      · exact mul_le_mul_of_nonneg_left (hd.trans (le_mul_of_one_le_right hpow hExp)) hD
    _ = (C * A + D) * x ^ (p + d) * (2 : ℝ) ^ e := by ring

#print axioms affine_time_absorption
end SharpETH.Crosswalk
