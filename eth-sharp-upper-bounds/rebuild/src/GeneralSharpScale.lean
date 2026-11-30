import OfficialDensity

set_option autoImplicit false
noncomputable section
namespace SharpETH

/-- The unrounded Appendix D exponent, on its stated large-input domain. -/
def generalScale (n : Nat) : ℝ :=
  (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.sqrt (Real.logb 2 (n : ℝ))

/-- Exact comparison to the manuscript: both executable logarithm ceilings
are charged, with a uniform factor two on the stated n ≥ 20 domain. -/
theorem officialDensity_compare {n : Nat} (hn : 20 ≤ n) :
    Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (officialDensity n : ℝ) ∧
      (officialDensity n : ℝ) ≤ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  let L := Real.logb 2 (n : ℝ)
  let a := Nat.clog 2 n
  have h20 : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 4 ≤ L := by
    calc
      4 = Real.logb 2 16 := by
        rw [show (16 : ℝ) = 2^4 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        norm_num
      _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have ha : (a : ℝ) = (Nat.ceil L : ℝ) := by
    exact congrArg (fun j : Nat => (j : ℝ)) (by
      simpa only [Nat.cast_ofNat] using (Real.natCeil_logb_natCast 2 n).symm : a = Nat.ceil L)
  have hLa : L ≤ (a : ℝ) := ha ▸ Nat.le_ceil L
  have haL : (a : ℝ) ≤ 2 * L := by
    rw [ha]
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    linarith
  have hpos : 0 < L := by linarith
  have hapos : 0 < (a : ℝ) := by linarith
  have hb : (2 : ℝ) ≤ Real.logb 2 L := by
    calc
      2 = Real.logb 2 4 := by
        rw [show (4 : ℝ) = 2^2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        norm_num
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL
  have hν : officialDensity n = Nat.ceil (Real.logb 2 (a : ℝ)) := by
    change Nat.clog 2 a = _
    simpa only [Nat.cast_ofNat] using (Real.natCeil_logb_natCast 2 a).symm
  have hUpper : Real.logb 2 (a : ℝ) ≤ 1 + Real.logb 2 L := by
    calc
      _ ≤ Real.logb 2 (2*L) := Real.logb_le_logb_of_le (by norm_num) hapos haL
      _ = _ := by rw [Real.logb_mul (by norm_num) hpos.ne', Real.logb_self_eq_one (by norm_num)]
  constructor
  · rw [hν]
    exact (Real.logb_le_logb_of_le (by norm_num) hpos hLa).trans (Nat.le_ceil _)
  · rw [hν]
    have hh := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (show 1 ≤ (a : ℝ) by linarith))
    change _ ≤ 2 * Real.logb 2 L
    linarith

/-- Charging a contraction at s = nν still gives the stated exponent at n;
this does not assume that the actual contraction width is at least n. -/
theorem officialDense_scale {n : Nat} (hn : 20 ≤ n) :
    ((n : ℝ) * officialDensity n) /
        Real.sqrt (Real.logb 2 ((n : ℝ) * officialDensity n)) ≤ 2 * generalScale n := by
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hν : 1 ≤ officialDensity n := officialDensity_eventually 1 n (by norm_num; omega)
  have hν' : (1 : ℝ) ≤ officialDensity n := by exact_mod_cast hν
  have hs : (n : ℝ) ≤ (n : ℝ) * officialDensity n := le_mul_of_one_le_right (by positivity) hν'
  have hh := Real.sqrt_le_sqrt (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith : 0 < (n:ℝ)) hs)
  unfold generalScale
  rw [← mul_div_assoc]
  calc
    _ ≤ ((n : ℝ) * officialDensity n) / Real.sqrt (Real.logb 2 (n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hp) hh
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (officialDensity_compare hn).2 (Nat.cast_nonneg _)

#print axioms officialDensity_compare
#print axioms officialDense_scale
end SharpETH




