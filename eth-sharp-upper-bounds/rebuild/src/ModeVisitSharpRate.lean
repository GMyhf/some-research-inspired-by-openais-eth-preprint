import LogAbsorption
import ModeVisitBudget

set_option autoImplicit false
namespace SharpETH.ModeBudget
open Filter
open scoped Topology

/-- The rectangular mode scan contributes only a sharp-scale additive
    exponent when its side and radix bit-width are fixed log powers.
    The pointwise hypotheses are envelope bounds, not machine receipts. -/
theorem eventually_rectangular_exponent (C D : ℝ) (a b : Nat)
    (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∀ᶠ x : ℝ in atTop, ∀ (J K : Nat),
      (J : ℝ) ≤ C * (Real.logb 2 x)^a →
      (Nat.clog 2 (K + 1) : ℝ) ≤ D * (Real.logb 2 x)^b →
      ((Nat.clog 2 (K + 1) * (J * J) : Nat) : ℝ) ≤
        (D * (C * C)) * (x / Real.sqrt (Real.logb 2 x)) := by
  filter_upwards [SharpETH.eventually_log_power_le_sharp_scale (b + (a + a)),
    eventually_ge_atTop (2 : ℝ)] with x hrate hx
  intro J K hj hk
  let L := Real.logb 2 x
  have hL : 0 ≤ L := (Real.logb_pos (by norm_num) (by linarith)).le
  have hJL : 0 ≤ C * L^a := mul_nonneg hC (pow_nonneg hL _)
  have hJpair : (J : ℝ) * (J : ℝ) ≤ (C * L^a) * (C * L^a) :=
    mul_le_mul hj hj (Nat.cast_nonneg _) hJL
  push_cast
  calc
    _ ≤ (D * L^b) * ((C * L^a) * (C * L^a)) :=
      mul_le_mul hk hJpair (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg hD (pow_nonneg hL _))
    _ = (D * (C * C)) * L^(b+(a+a)) := by simp only [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrate (mul_nonneg hD (mul_nonneg hC hC))

#print axioms eventually_rectangular_exponent
/-- A polynomial radix already has logarithmic bit width; the bound includes
    the zero-cap case K = 0 and all rounding. -/
theorem radix_clog_le (x : ℝ) (p K : Nat) (hx : 2 ≤ x) (hK : (K : ℝ) + 1 ≤ x^p) :
    (Nat.clog 2 (K+1) : ℝ) ≤ ((p : ℝ) + 1) * Real.logb 2 x := by
  have hK1 : 1 ≤ ((K+1 : Nat) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlog : Real.logb 2 (((K+1 : Nat) : ℝ)) ≤ (p : ℝ) * Real.logb 2 x := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hK)
  have h1 : 1 ≤ Real.logb 2 x := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 x := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
  rw [← Real.natCeil_logb_natCast 2 (K+1)]
  have hc := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hK1)
  calc
    _ ≤ Real.logb 2 (((K+1 : Nat) : ℝ)) + 1 := hc.le
    _ ≤ (p : ℝ) * Real.logb 2 x + 1 := add_le_add_right hlog _
    _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add_left h1 _

/-- Convenient source-rate interface: polynomial support budget, polylogarithmic
    number of groups, and every rejected vector charged too. -/
theorem eventually_rectangular_exponent_of_poly_radix (C : ℝ) (a p : Nat)
    (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (J K : Nat),
      (J : ℝ) ≤ C * (Real.logb 2 x)^a →
      (K : ℝ) + 1 ≤ x^p →
      ((Nat.clog 2 (K + 1) * (J * J) : Nat) : ℝ) ≤
        (((p : ℝ) + 1) * (C * C)) * (x / Real.sqrt (Real.logb 2 x)) := by
  filter_upwards [eventually_rectangular_exponent C ((p : ℝ) + 1) a 1 hC (by positivity),
    eventually_ge_atTop (2 : ℝ)] with x h hx
  intro J K hj hk
  apply h J K hj
  simpa using radix_clog_le x p K hx hk

#print axioms radix_clog_le
#print axioms eventually_rectangular_exponent_of_poly_radix

/-- The manuscript's quarter-root grouping also permits the full rectangular
    scan. The hypothesis on J squared allows the harmless ceiling constant. -/
theorem eventually_rectangular_exponent_of_quarter_groups (C : ℝ) (p : Nat)
    (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (J K : Nat),
      ((J : ℝ) * (J : ℝ)) ≤ C * Real.sqrt x →
      (K : ℝ) + 1 ≤ x^p →
      ((Nat.clog 2 (K + 1) * (J * J) : Nat) : ℝ) ≤
        (((p : ℝ) + 1) * C) * (x / Real.sqrt (Real.logb 2 x)) := by
  filter_upwards [SharpETH.eventually_log_power_le_sharp_scale 3,
    eventually_ge_atTop (2 : ℝ)] with x hrate hx
  intro J K hj hk
  let L := Real.logb 2 x
  have h1 : 1 ≤ L := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 x := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
  have hL : 0 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hs : 1 ≤ Real.sqrt L := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt h1
  have hcub : L^3 ≤ x := hrate.trans (div_le_self hx0 hs)
  have hsmall : L * Real.sqrt L ≤ Real.sqrt x := by
    apply (sq_le_sq₀ (mul_nonneg hL (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hx0]
    simpa only [pow_succ] using hcub
  have habsorb : Real.sqrt x * L ≤ x / Real.sqrt L := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hLp)).2
    calc
      _ = Real.sqrt x * (L * Real.sqrt L) := mul_assoc _ _ _
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx0
  push_cast
  calc
    _ ≤ (((p : ℝ) + 1) * L) * (C * Real.sqrt x) :=
      mul_le_mul (radix_clog_le x p K hx hk) hj
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (by positivity) hL)
    _ = (((p : ℝ) + 1) * C) * (Real.sqrt x * L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left habsorb (mul_nonneg (by positivity) hC)

#print axioms eventually_rectangular_exponent_of_quarter_groups

end SharpETH.ModeBudget





