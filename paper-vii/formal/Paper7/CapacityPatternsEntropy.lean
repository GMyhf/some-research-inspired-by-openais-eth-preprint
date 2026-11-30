import Paper7.CapacityPatternsGraphs
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Exact exponential bounds for the Hamming balls in the signed-capacity argument.
The entropy in Mathlib uses natural logarithms. -/

namespace Paper7.CapacityPatternsEntropy

open scoped BigOperators
open Paper7.CapacityPatternsFinite Paper7.CapacityPatternsGraphs

/-- Exponential tilt of the exact Hamming-ball volume by the binomial theorem. -/
theorem volume_tilted_le (n r : ℕ) (hr : r ≤ n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (volume n r : ℝ) * t ^ r ≤ (1 + t) ^ n := by
  rw [volume, Nat.cast_sum, Finset.sum_mul, add_comm 1 t, add_pow t 1 n]
  simp only [one_pow, mul_one]
  calc
    _ ≤ ∑ j ∈ Finset.range (r + 1), t ^ j * (n.choose j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ht0 ht1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hr _))
      (fun j _ _ => mul_nonneg (pow_nonneg ht0 j) (Nat.cast_nonneg _))

/-- A binary Hamming ball of radius at most q*n has volume at most exp(n H(q)).
This includes q=0, q=1/2, n=0 and r=0. -/
theorem volume_entropy_le (n r : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1/2)
    (hr : (r : ℝ) ≤ q * n) : (volume n r : ℝ) ≤ Real.exp (n * Real.binEntropy q) := by
  by_cases hq : q = 0
  · subst q
    have : r = 0 := by simpa using hr
    subst r
    simp [volume]
  have hp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
  have h1 : 0 < 1 - q := by linarith
  let t := q / (1 - q)
  have ht0 : 0 < t := div_pos hp h1
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ h1).mpr
    linarith
  have hrn : r ≤ n := by
    have : (r : ℝ) ≤ n := hr.trans (by
      nlinarith [mul_nonneg (show 0 ≤ 1 - q by linarith) (Nat.cast_nonneg n : 0 ≤ (n : ℝ))])
    exact_mod_cast this
  have htq : 1 + t = (1 - q)⁻¹ := by
    dsimp [t]
    field_simp
    ring
  have heq : Real.exp (n * Real.binEntropy q) * t ^ (q * n) = (1 + t) ^ n := by
    rw [Real.rpow_def_of_pos ht0, ← Real.exp_add, ← Real.rpow_natCast (1 + t) n,
      Real.rpow_def_of_pos (by linarith : 0 < 1 + t), Real.exp_injective.eq_iff, htq,
      Real.binEntropy]
    simp only [Real.log_inv, t, Real.log_div hq h1.ne']
    ring
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos ht0 (q * n))).mp
  calc
    _ ≤ (volume n r : ℝ) * t ^ r := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hr
    _ ≤ _ := (volume_tilted_le n r hrn t ht0.le ht1).trans_eq heq.symm

/-- Convert a natural-log capacity gap into the strict exact covering inequality.
An empty family also satisfies the conclusion. -/
theorem entropy_cover_gap (H n r : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1/2)
    (hr : (r : ℝ) ≤ q * n) (h : Real.log H + n * Real.binEntropy q < n * Real.log 2) :
    H * volume n r < 2 ^ n := by
  by_cases hH : H = 0
  · simp [hH]
  have hpos : 0 < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH
  have hh : (H : ℝ) * Real.exp (n * Real.binEntropy q) < (2 : ℝ) ^ n := by
    have he := Real.exp_lt_exp.mpr h
    rwa [Real.exp_add, Real.exp_log hpos, Real.exp_nat_mul (Real.log 2) n, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  have hbound := mul_le_mul_of_nonneg_left (volume_entropy_le n r q hq0 hq1 hr) hpos.le
  exact_mod_cast hbound.trans_lt hh

/-- Hoeffding's binary-cube tail with its explicit constant, obtained by
tilting at 4s and using the scalar hyperbolic-cosine inequality. -/
theorem volume_hoeffding (n r : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hr : (r : ℝ) ≤ (1/2 - s) * n) :
    (volume n r : ℝ) ≤ 2 ^ n * Real.exp (-2 * s ^ 2 * n) := by
  have hrn : r ≤ n := by
    exact_mod_cast hr.trans (by nlinarith [mul_nonneg hs (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] :
      (1/2 - s) * n ≤ n)
  have hsingle : 1 + Real.exp (-4 * s) ≤ 2 * Real.exp (-2 * s + 2 * s ^ 2) := by
    calc
      _ = Real.exp (-2 * s) * (Real.exp (2 * s) + Real.exp (-(2 * s))) := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add, show -2*s + 2*s = 0 by ring,
          show -2*s + -(2*s) = -4*s by ring, Real.exp_zero]
      _ = (2 * Real.exp (-2 * s)) * Real.cosh (2 * s) := by rw [Real.cosh_eq]; ring
      _ ≤ (2 * Real.exp (-2 * s)) * Real.exp ((2 * s) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have ht := volume_tilted_le n r hrn (Real.exp (-4 * s)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith))
  have hb := ht.trans (pow_le_pow_left₀ (by positivity) hsingle n)
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hb
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (r * (-4 * s)))).mp
  refine hb.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hr)]

theorem hoeffding_cover_gap (H n r : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hr : (r : ℝ) ≤ (1/2 - s) * n) (h : Real.log H < 2 * s ^ 2 * n) :
    H * volume n r < 2 ^ n := by
  by_cases hH : H = 0
  · simp [hH]
  have hpos : 0 < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH
  have hcoef : (H : ℝ) * Real.exp (-2 * s ^ 2 * n) < 1 := by
    rw [← Real.exp_log hpos, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  have hbound := mul_le_mul_of_nonneg_left (volume_hoeffding n r s hs hr) hpos.le
  have hfinal : (H : ℝ) * (volume n r : ℝ) < (2 : ℝ) ^ n := by
    calc
      _ ≤ _ := hbound
      _ = (2 : ℝ)^n * (H * Real.exp (-2 * s ^ 2 * n)) := by ring
      _ < _ := by simpa only [mul_one] using mul_lt_mul_of_pos_left hcoef (by positivity : 0 < (2 : ℝ)^n)
  exact_mod_cast hfinal

end Paper7.CapacityPatternsEntropy

#print axioms Paper7.CapacityPatternsEntropy.volume_tilted_le
#print axioms Paper7.CapacityPatternsEntropy.volume_entropy_le
#print axioms Paper7.CapacityPatternsEntropy.entropy_cover_gap
#print axioms Paper7.CapacityPatternsEntropy.volume_hoeffding
#print axioms Paper7.CapacityPatternsEntropy.hoeffding_cover_gap
