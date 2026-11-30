import Paper7.AlgebraEuclideanCuts
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean terminal coordinates and the two-supplier construction.
Every wire length in the transport cost is a distance in `EuclideanSpace`. -/

namespace Paper7.EuclideanCuts

open Finset
open scoped BigOperators RealInnerProductSpace

variable {V E : Type*} [Fintype E] [DecidableEq E]

abbrev Space (E : Type*) := EuclideanSpace ℝ E

/-- Half-edges occupy opposite unit coordinate vectors. -/
noncomputable def site (e : E) (s : Bool) : Space E :=
  EuclideanSpace.single e (if s then 1 else -1)

private noncomputable def multiplier (s : Bool) : ℝ := if s then 1/2 else -(1/2)

/-- The two supplier sites lie at `z/2` and `-z/2`. -/
noncomputable def supplier (s : Bool) (z : Space E) := multiplier s • z

/-- The vector sum of terminals on the true side, in orthogonal edge coordinates. -/
noncomputable def gradient (p : E → Bool → V) (c : V → Bool) (w : E → ℝ) : Space E :=
  WithLp.toLp 2 fun e => (if c (p e true) then w e else 0) - (if c (p e false) then w e else 0)

/-- The root-sum-square cost of actual crossing edges. -/
noncomputable def magnitude (p : E → Bool → V) (c : V → Bool) (w : E → ℝ) : ℝ :=
  Real.sqrt (∑ e ∈ boundary p c, (w e)^2)

omit [DecidableEq E] in
theorem gradient_norm (p : E → Bool → V) (c : V → Bool) (w : E → ℝ) :
    ‖gradient p c w‖ = magnitude p c w := by
  rw [EuclideanSpace.norm_eq]
  unfold magnitude boundary
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  cases h₁ : c (p e false) <;> cases h₂ : c (p e true) <;>
    simp [gradient,PiLp.toLp_apply,h₁,h₂,Real.norm_eq_abs,sq_abs]

/-- Total terminal transport charges exactly one `w e` for each incident half-edge. -/
noncomputable def transport (p : E → Bool → V) (c : V → Bool) (w : E → ℝ) (z : Space E) : ℝ :=
  ∑ e, w e*(dist (site e false) (supplier (c (p e false)) z) +
    dist (site e true) (supplier (c (p e true)) z))

private theorem site_norm (e : E) (s : Bool) : ‖site e s‖=1 := by cases s <;> simp [site]

omit [DecidableEq E] in
private theorem supplier_norm (s : Bool) (z : Space E) : ‖supplier s z‖=‖z‖/2 := by
  cases s <;> simp [supplier,multiplier,norm_smul] <;> ring

omit [DecidableEq E] in
theorem supplier_dist (z : Space E) : dist (supplier true z) (supplier false z) = ‖z‖ := by
  rw [dist_eq_norm,supplier,supplier,← sub_smul]
  norm_num [multiplier]

private theorem terminal_tangent (e : E) (s side : Bool) (z : Space E) :
    dist (site e s) (supplier side z) ≤
      1 - (inner ℝ (site e s) (supplier side z)) + ‖z‖^2/8 := by
  have h := GeometryBudget.distance_tangent (K:=ℝ) ‖site e s-supplier side z‖
    (inner ℝ (site e s) (supplier side z)) (‖supplier side z‖^2) (by
    rw [norm_sub_sq_real, site_norm]; ring)
  rw [supplier_norm] at h
  rw [dist_eq_norm]; linarith

/-- Summing actual terminal distances yields the affine/quadratic displacement estimate. -/
theorem transport_tangent (p : E → Bool → V) (c : V → Bool) (w : E → ℝ)
    (hw : ∀ e, 0≤w e) (z : Space E) :
    transport p c w z ≤ 2*(∑ e,w e) - (inner ℝ (gradient p c w) z) + (∑ e,w e)*‖z‖^2/4 := by
  have per (e : E) : w e*(dist (site e false) (supplier (c (p e false)) z) +
      dist (site e true) (supplier (c (p e true)) z)) ≤
      2*w e - (gradient p c w) e*z e + w e*(‖z‖^2/4) := by
    have ht := add_le_add (terminal_tangent e false (c (p e false)) z)
      (terminal_tangent e true (c (p e true)) z)
    apply (mul_le_mul_of_nonneg_left ht (hw e)).trans
    cases h₁ : c (p e false) <;> cases h₂ : c (p e true) <;>
      simp [gradient,site,supplier,multiplier,PiLp.toLp_apply,EuclideanSpace.inner_single_left,
        PiLp.smul_apply,h₁,h₂,smul_eq_mul] <;> linarith
  unfold transport
  apply (sum_le_sum (fun e _ => per e)).trans_eq
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm (z _) ((gradient p c w) _)]
  ring

/-- Every tensor of the format can be routed from a single coincident supplier. -/
theorem transport_zero (p : E → Bool → V) (c : V → Bool) (w : E → ℝ) :
    transport p c w 0 = 2*(∑ e,w e) := by
  simp only [transport,supplier,smul_zero,dist_zero_right,site_norm,one_add_one_eq_two,← Finset.sum_mul]
  ring

/-- A placement realizing the stationary upper bound exists, with a rank wire of the
actual Euclidean length between the suppliers. -/
theorem two_suppliers (p : E → Bool → V) (c : V → Bool) (w : E → ℝ)
    (hw : ∀ e, 0≤w e) (hW : 0<∑ e,w e) (rankCost : ℝ) (hr : 0≤rankCost) :
    ∃ z : Space E, transport p c w z + dist (supplier true z) (supplier false z)*rankCost ≤
      2*(∑ e,w e) - (max (magnitude p c w-rankCost) 0)^2/(∑ e,w e) := by
  let W := ∑ e,w e
  let a := gradient p c w
  let B := magnitude p c w
  have hn : ‖a‖=B := gradient_norm p c w
  have hW' : 0<W := hW
  by_cases h : B≤rankCost
  · refine ⟨0,?_⟩
    change transport p c w 0 + dist _ _*rankCost ≤ 2*W - (max (B-rankCost) 0)^2/W
    rw [transport_zero,supplier_dist,norm_zero,max_eq_right (sub_nonpos.mpr h)]
    simp [W]
  · have hB : 0<B := lt_of_le_of_lt hr (lt_of_not_ge h)
    let t := 2*(B-rankCost)/W
    have ht : 0≤t := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (le_of_not_ge h))) hW'.le
    let z : Space E := (t/B) • a
    have hzn : ‖z‖=t := by
      rw [show z=(t/B) • a from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht hB.le),hn,
        div_mul_cancel₀ _ hB.ne']
    have hzi : (inner ℝ a z)=t*B := by
      rw [show z=(t/B) • a from rfl,real_inner_smul_self_right,hn]
      field_simp
    refine ⟨z,?_⟩
    change transport p c w z + dist _ _*rankCost ≤ 2*W - (max (B-rankCost) 0)^2/W
    have he := transport_tangent p c w hw z
    change transport p c w z ≤ 2*W-(inner ℝ a z)+W*‖z‖^2/4 at he
    rw [hzi,hzn] at he
    rw [supplier_dist,hzn,max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),
      ← GeometryBudget.displaced_price W B rankCost hW'.ne']
    exact add_le_add_right he _

#print axioms gradient_norm
#print axioms supplier_dist
#print axioms transport_tangent
#print axioms transport_zero
#print axioms two_suppliers

end Paper7.EuclideanCuts
