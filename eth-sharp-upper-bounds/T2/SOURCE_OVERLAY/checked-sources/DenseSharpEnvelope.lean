import DenseMonotoneRate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
noncomputable section
namespace SharpETH.DenseRate

theorem log_envelope {s C d : ℝ} (hs : 1 < s) (hC : 2 ≤ C) (hd : 0 < d)
    (hcut : d ≤ 2 * s ^ (9 / 10 : ℝ)) :
    Real.log s ≤ 10 * Real.log (2 + C*s/d) := by
  have hs0 : 0 < s := by linarith
  have hp : 0 < s ^ (1/10 : ℝ) := Real.rpow_pos_of_pos hs0 _
  have hrun : s ^ (1/10 : ℝ) ≤ C*s/d := by
    apply (le_div_iff₀ hd).2
    calc
      _ ≤ s ^ (1/10 : ℝ) * (2 * s ^ (9/10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcut hp.le
      _ = 2 * s := by
        rw [show s ^ (1/10 : ℝ) * (2 * s ^ (9/10 : ℝ)) =
          2 * (s ^ (1/10 : ℝ) * s ^ (9/10 : ℝ)) by ring,
          ← Real.rpow_add hs0, show (1/10 : ℝ) + 9/10 = 1 by norm_num, Real.rpow_one]
      _ ≤ C * s := mul_le_mul_of_nonneg_right hC hs0.le
  have h := Real.log_le_log hp (show s ^ (1/10 : ℝ) ≤ 2+C*s/d by linarith)
  rw [Real.log_rpow hs0] at h
  linarith

/-- Compare at the worst permitted width, never replace the denominator of a
    small graph by that of a large one. This is numerical, not a padding theorem. -/
theorem physical_width_envelope {s C m d : ℝ} (hs : 1 < s) (hC : 2 ≤ C)
    (hm0 : 0 ≤ m) (hm : m ≤ C*s) (hd : 0 < d)
    (hcut : d ≤ 2 * s ^ (9 / 10 : ℝ)) :
    scale m d ≤ (C * Real.sqrt 10) * (s / Real.sqrt (Real.log s)) := by
  apply (scale_mono_width hd hm0 hm).trans
  have hs0 : 0 < s := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hq : 1 < 2 + C*s/d := by
    have h : 0 ≤ C*s/d := by positivity
    linarith
  have hl := Real.log_pos hq
  have hh := Real.sqrt_le_sqrt (log_envelope hs hC hd hcut)
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (10:ℝ))] at hh
  rw [scale, ← mul_div_assoc]
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hl) (Real.sqrt_pos.2 (Real.log_pos hs))).2
  calc
    (C*s) * Real.sqrt (Real.log s) ≤ (C*s) * (Real.sqrt 10 * Real.sqrt (Real.log (2+C*s/d))) :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg hC0 hs0.le)
    _ = _ := by ring

theorem ceil_degree_envelope {s : ℝ} {actual : Nat} (hs : 1 < s)
    (hactual : actual ≤ Nat.ceil (s ^ (9/10 : ℝ))) :
    ((max actual (Nat.ceil (s ^ (9/10 : ℝ))) : Nat) : ℝ) ≤
      2 * s ^ (9/10 : ℝ) := by
  have h1 : 1 ≤ s ^ (9/10 : ℝ) := Real.one_le_rpow hs.le (by norm_num)
  have h := Nat.ceil_lt_add_one (show 0 ≤ s ^ (9/10 : ℝ) by linarith)
  rw [max_eq_right hactual]
  linarith

#print axioms log_envelope
#print axioms physical_width_envelope
#print axioms ceil_degree_envelope
end SharpETH.DenseRate

