import GeneralSharpScale
import DenseNativeFee

set_option autoImplicit false
noncomputable section
namespace SharpETH

theorem officialDense_fee {n M d : Nat} {C : ℝ} (hn : 20 ≤ n) (hC : 2 ≤ C)
    (hM : (M : ℝ) ≤ C * ((n : ℝ) * officialDensity n))
    (hd : d ≤ Nat.ceil (((n : ℝ) * officialDensity n)^(9/10 : ℝ))) :
    Paper7.CircuitBlocks.fee M (max d (Nat.ceil (((n : ℝ) * officialDensity n)^(9/10 : ℝ)))) ≤
      (2 * C * Real.sqrt 10) * generalScale n := by
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hν : 1 ≤ officialDensity n := officialDensity_eventually 1 n (by norm_num; omega)
  have hν' : (1 : ℝ) ≤ officialDensity n := by exact_mod_cast hν
  have hl : (n : ℝ) ≤ (n : ℝ) * officialDensity n := le_mul_of_one_le_right (by positivity) hν'
  have hs : 1 < (n : ℝ) * officialDensity n := by linarith
  calc
    _ ≤ (C * Real.sqrt 10) * (((n : ℝ) * officialDensity n) /
        Real.sqrt (Real.logb 2 ((n : ℝ) * officialDensity n))) :=
          DenseRate.native_fee_with_ceil_cutoff hs hC hM hd
    _ ≤ (C * Real.sqrt 10) * (2 * generalScale n) :=
      mul_le_mul_of_nonneg_left (officialDense_scale hn) (by positivity)
    _ = _ := by ring

#print axioms officialDense_fee
end SharpETH

