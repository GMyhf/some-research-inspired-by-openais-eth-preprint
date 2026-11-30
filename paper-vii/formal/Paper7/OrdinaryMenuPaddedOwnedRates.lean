import Paper7.OrdinaryMenuPaddedBudget
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Sqrt

/-! A real exponential lower bound from the exact integer route budget.
The source exponent and its floor are not replaced by an asymptotic premise. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open Filter
open scoped Topology

theorem binary_log_root {N : ℕ} (large : 2 ≤ N) :
    ((Nat.clog 2 N).sqrt : ℝ) ≤ 2 * Real.sqrt (Real.logb 2 N) := by
  have unit : 1 ≤ Real.logb 2 (N : ℝ) := by
    have h := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num : 1 < (2 : ℝ))
      (by norm_num : 0 < (2 : ℝ)) (show (2 : ℝ) ≤ N by exact_mod_cast large)
    simpa only [Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))] using h
  have ceiling : (Nat.clog 2 N : ℝ) ≤ 2 * Real.logb 2 (N : ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 (N : ℝ) by linarith)
    have ceil_ : ⌈Real.logb 2 (N : ℝ)⌉₊ = Nat.clog 2 N := by
      simpa only [Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 N
    rw [ceil_] at h
    linarith
  have integer_square : ((Nat.clog 2 N).sqrt : ℝ) ^ 2 ≤ (Nat.clog 2 N : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (Nat.clog 2 N)
  have real_square := Real.sq_sqrt (show 0 ≤ Real.logb 2 (N : ℝ) by linarith)
  apply (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ ((Nat.clog 2 N).sqrt : ℝ))
    (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (Real.logb 2 (N : ℝ)))).mp
  nlinarith only [integer_square, ceiling, real_square, unit]

theorem real_exponential_rate : ∀ᶠ N : ℕ in atTop, ∀ C : ℕ,
    2 ^ logarithmicMargin N ≤ C →
      (2 : ℝ) ^ ((N : ℝ) / (96337920000 * Real.sqrt (Real.logb 2 N))) ≤ C := by
  filter_upwards [logarithmic_exponent, eventually_ge_atTop 2] with N scale large
  intro C lower
  have scale_ : (N : ℝ) ≤ 48168960000 * (logarithmicMargin N : ℝ) *
      ((Nat.clog 2 N).sqrt : ℝ) := by exact_mod_cast scale
  have grow := mul_le_mul_of_nonneg_left (binary_log_root large)
    (show (0 : ℝ) ≤ 48168960000 * (logarithmicMargin N : ℝ) by positivity)
  have log_positive : 0 < Real.logb 2 (N : ℝ) :=
    Real.logb_pos (by norm_num : 1 < (2 : ℝ))
      (show 1 < (N : ℝ) by exact_mod_cast (show 1 < N by omega))
  have denominator : 0 < 96337920000 * Real.sqrt (Real.logb 2 (N : ℝ)) := by
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr log_positive)
  have exponent : (N : ℝ) / (96337920000 * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
      (logarithmicMargin N : ℝ) := by
    apply (div_le_iff₀ denominator).mpr
    nlinarith only [scale_, grow]
  have powers := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) exponent
  rw [Real.rpow_natCast] at powers
  exact powers.trans (by exact_mod_cast lower)

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.binary_log_root
#print axioms Paper7.OrdinaryMenuCore.Padded.real_exponential_rate
