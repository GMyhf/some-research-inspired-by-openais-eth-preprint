import DenseSharpEnvelope
import Paper7.CircuitBlocksSparseCSPRate

set_option autoImplicit false
noncomputable section
namespace SharpETH.DenseRate
open Paper7.CircuitBlocks

/-- The frozen CP74 bit-base fee obeys the sharp bound at the actual width,
    including the empty graph, uniformly up to the declared scale C. -/
theorem native_fee_envelope {s C : ℝ} {M d : Nat} (hs : 1 < s) (hC : 2 ≤ C)
    (hM : (M : ℝ) ≤ C*s) (hd : 0 < d)
    (hcut : (d : ℝ) ≤ 2 * s ^ (9/10 : ℝ)) :
    fee M d ≤ (C * Real.sqrt 10) * (s / Real.sqrt (Real.logb 2 s)) := by
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hC0 : 0 ≤ C := by linarith
  have eq : fee M d = SparseCSP.rate M d := by
    by_cases z : M = 0 <;> simp [fee, SparseCSP.rate, z]
  rw [eq]
  apply (SparseCSP.rate_mono (Nat.cast_nonneg M) hM dp).trans
  have hq : 1 < 2 + C*s/(d:ℝ) := by
    have h : 0 ≤ C*s/(d:ℝ) := by positivity
    linarith
  have hl := Real.logb_pos (by norm_num : (1:ℝ)<2) hq
  have hls := Real.logb_pos (by norm_num : (1:ℝ)<2) hs
  have hlog : Real.logb 2 s ≤ 10 * Real.logb 2 (2+C*s/(d:ℝ)) := by
    unfold Real.logb
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (log_envelope hs hC dp hcut) (Real.log_pos (by norm_num)).le
  have hh := Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (10:ℝ))] at hh
  unfold SparseCSP.rate
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hl) (Real.sqrt_pos.2 hls)).2
  calc
    (C*s) * Real.sqrt (Real.logb 2 s) ≤
        (C*s) * (Real.sqrt 10 * Real.sqrt (Real.logb 2 (2+C*s/(d:ℝ)))) :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg hC0 hs0.le)
    _ = _ := by ring

theorem native_fee_with_ceil_cutoff {s C : ℝ} {M d : Nat} (hs : 1 < s) (hC : 2 ≤ C)
    (hM : (M : ℝ) ≤ C*s) (hd : d ≤ Nat.ceil (s ^ (9/10 : ℝ))) :
    fee M (max d (Nat.ceil (s ^ (9/10 : ℝ)))) ≤
      (C * Real.sqrt 10) * (s / Real.sqrt (Real.logb 2 s)) := by
  apply native_fee_envelope hs hC hM _ (ceil_degree_envelope hs hd)
  have h1 : 0 < s ^ (9/10 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  exact (Nat.ceil_pos.mpr h1).trans_le (le_max_right _ _)

#print axioms native_fee_envelope
#print axioms native_fee_with_ceil_cutoff
end SharpETH.DenseRate

