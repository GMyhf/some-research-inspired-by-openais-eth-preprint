import OfficialDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section
namespace SharpETH
open Filter
open scoped Topology

/-- The actual polylog-degree envelope is below the manuscript's 9/10 cap
eventually. The bound explicitly includes the executable ceiling in λ. -/
theorem eventually_degree_cutoff (C : ℝ) (q : Nat) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (a d : Nat),
      (a : ℝ) ≤ Real.logb 2 x + 1 →
      (d : ℝ) ≤ C * x^(3/4:ℝ) * (a:ℝ)^q →
      (d : ℝ) ≤ x^(9/10:ℝ) := by
  let u : ℝ := Real.log 2
  have hu : 0 < u := Real.log_pos (by norm_num)
  let B : ℝ := (C+1) * (2/u)^q
  have hB : 0 < B := by dsimp [B]; positivity
  have small := (Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_rpow_atTop (s := (3/20:ℝ)) (q:ℝ) (by norm_num)))
      (c:=1/B) (one_div_pos.mpr hB)
  filter_upwards [small, eventually_ge_atTop (2:ℝ)] with x hs hx
  intro a d ha hd
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hL : 1 ≤ Real.logb 2 x := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
  have ha' : (a:ℝ) ≤ (2/u)*Real.log x := by
    calc
      _ ≤ 2*Real.logb 2 x := by linarith
      _ = _ := by unfold Real.logb; dsimp only [u]; ring
  have hsmall : (Real.log x)^q ≤ (1/B)*x^(3/20:ℝ) := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl q),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] using hs
  have hc : C*(2/u)^q ≤ B := by
    dsimp [B]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpow : (a:ℝ)^q ≤ ((2/u)*Real.log x)^q :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) ha' _
  calc
    _ ≤ C * x^(3/4:ℝ) * (a:ℝ)^q := hd
    _ ≤ C * x^(3/4:ℝ) * (((2/u)*Real.log x)^q) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = x^(3/4:ℝ) * ((C*(2/u)^q) * (Real.log x)^q) := by rw [mul_pow]; ring
    _ ≤ x^(3/4:ℝ) * (B * ((1/B)*x^(3/20:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hc hsmall (by positivity) hB.le) (by positivity)
    _ = x^(3/4:ℝ) * x^(3/20:ℝ) := by congr 1; rw [←mul_assoc, mul_one_div_cancel hB.ne', one_mul]
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num

#print axioms eventually_degree_cutoff
end SharpETH



