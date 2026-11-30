import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace SharpETH
open Filter
open scoped Topology

/-- Every fixed logarithmic power used for local enumeration is absorbed
without consuming an extra log-log factor in the main exponent. -/
theorem eventually_log_power_le_sharp_scale (r : ℕ) :
    ∀ᶠ x : ℝ in atTop, (Real.logb 2 x)^r ≤ x / Real.sqrt (Real.logb 2 x) := by
  have h0 := (Asymptotics.isLittleO_iff.mp
    (Real.isLittleO_pow_logb_id_atTop (b := 2) (n := r+1))) (c := 1) (by norm_num)
  filter_upwards [h0, eventually_ge_atTop (2 : ℝ)] with x h hx
  have l : 1 ≤ Real.logb 2 x := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
  have lp : 0 < Real.logb 2 x := lt_of_lt_of_le (by norm_num) l
  have g : (Real.logb 2 x)^(r+1) ≤ x := by
    simpa only [id, Real.norm_of_nonneg (pow_nonneg lp.le _),
      Real.norm_of_nonneg (show 0 ≤ x by linarith),one_mul] using h
  have root : Real.sqrt (Real.logb 2 x) ≤ Real.logb 2 x := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) lp.le).mp
    rw [Real.sq_sqrt lp.le]
    nlinarith only [mul_nonneg (sub_nonneg.mpr l) lp.le]
  rw [le_div_iff₀ (Real.sqrt_pos.2 lp)]
  calc
    _ ≤ (Real.logb 2 x)^r * Real.logb 2 x :=
      mul_le_mul_of_nonneg_left root (pow_nonneg lp.le _)
    _ = (Real.logb 2 x)^(r+1) := (pow_succ _ _).symm
    _ ≤ x := g

#print axioms eventually_log_power_le_sharp_scale
end SharpETH
