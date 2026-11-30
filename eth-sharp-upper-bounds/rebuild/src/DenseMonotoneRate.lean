import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace SharpETH.DenseRate

def scale (m d : ℝ) : ℝ := m / Real.sqrt (Real.log (2 + m/d))

theorem scale_mono_width {m M d : ℝ} (hd : 0 < d) (hm : 0 ≤ m) (hM : m ≤ M) :
    scale m d ≤ scale M d := by
  by_cases hzero : m = 0
  · subst m
    simp only [scale, zero_div]
    exact div_nonneg (le_trans hm hM) (Real.sqrt_nonneg _)
  have mpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hzero)
  have Mpos : 0 < M := mpos.trans_le hM
  let t := m/M
  have t0 : 0 ≤ t := div_nonneg hm Mpos.le
  have t1 : t ≤ 1 := (div_le_one Mpos).2 hM
  have tm : t * M = m := div_mul_cancel₀ m Mpos.ne'
  have rowpos : 0 < 2 + M/d := by positivity
  have rowmid : 1 < 2 + m/d := by
    have h : 0 ≤ m/d := div_nonneg hm hd.le
    linarith
  have rowtop : 1 < 2 + M/d := by
    have h : 0 ≤ M/d := div_nonneg Mpos.le hd.le
    linarith
  have mix := strictConcaveOn_log_Ioi.concaveOn.2
    (x := 2) (y := 2 + M/d)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show 2 + M/d ∈ Set.Ioi 0 from rowpos)
    (sub_nonneg.mpr t1) t0 (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at mix
  have key : (1-t)*2 + t*(2 + M/d) = 2 + m/d := by
    calc
      _ = 2 + (t*M)/d := by ring
      _ = _ := by rw [tm]
  rw [key] at mix
  have hw : t * Real.log (2+M/d) ≤ Real.log (2+m/d) :=
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr t1) (Real.log_nonneg (by norm_num)))).trans mix
  have hs : t * Real.sqrt (Real.log (2+M/d)) ≤ Real.sqrt (Real.log (2+m/d)) := by
    have hl := (Real.log_pos rowtop).le
    have hr := (Real.log_pos rowmid).le
    apply (sq_le_sq₀ (mul_nonneg t0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hl, Real.sq_sqrt hr]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg t0 (sub_nonneg.mpr t1)]) hl).trans hw
  unfold scale
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 (Real.log_pos rowmid))
    (Real.sqrt_pos.2 (Real.log_pos rowtop))).2
  calc
    m * Real.sqrt (Real.log (2+M/d)) =
        M * (t * Real.sqrt (Real.log (2+M/d))) := by rw [← tm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs Mpos.le

#print axioms scale_mono_width
end SharpETH.DenseRate


