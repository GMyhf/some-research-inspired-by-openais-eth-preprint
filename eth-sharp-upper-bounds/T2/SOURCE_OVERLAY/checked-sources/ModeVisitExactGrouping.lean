import ModeVisitSharpRate

set_option autoImplicit false
namespace SharpETH.ModeBudget
open Filter
open scoped Topology

/-- The ceiling in the manuscript's grouping can be retained exactly. -/
theorem quarter_group_square (x : ℝ) (hx : 1 ≤ x) :
    ((Nat.ceil (Real.sqrt (Real.sqrt x)) : ℝ) *
      (Nat.ceil (Real.sqrt (Real.sqrt x)) : ℝ)) ≤ 4 * Real.sqrt x := by
  let t := Real.sqrt (Real.sqrt x)
  let z := (Nat.ceil t : ℝ)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have z0 : 0 ≤ z := Nat.cast_nonneg _
  have ht1 : 1 ≤ t := by
    have h : 1 ≤ Real.sqrt x := by simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt hx)
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt h)
  have hz : z ≤ 2*t := by
    have := Nat.ceil_lt_add_one t0
    change z < t+1 at this
    linarith
  change z*z ≤ _
  calc
    _ ≤ (2*t)*(2*t) := mul_le_mul hz hz z0 (by positivity)
    _ = 4*t^2 := by ring
    _ = _ := by rw [show t^2 = Real.sqrt x from Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem eventually_manuscript_mode_integer_exponent (p : Nat) :
    ∀ᶠ x : ℝ in atTop, ∀ K : Nat, (K : ℝ) + 1 ≤ x^p →
      (↑(Nat.clog 2 (K+1) *
        (Nat.ceil (Real.sqrt (Real.sqrt x)) * Nat.ceil (Real.sqrt (Real.sqrt x)))) : ℝ) ≤
          (4 * ((p : ℝ)+1)) * (x / Real.sqrt (Real.logb 2 x)) := by
  filter_upwards [eventually_rectangular_exponent_of_quarter_groups 4 p (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with x h hx
  intro K hk
  simpa only [mul_comm ((p : ℝ) + 1) 4] using
    h _ K (quarter_group_square x hx) hk

#print axioms quarter_group_square
#print axioms eventually_manuscript_mode_integer_exponent
end SharpETH.ModeBudget



