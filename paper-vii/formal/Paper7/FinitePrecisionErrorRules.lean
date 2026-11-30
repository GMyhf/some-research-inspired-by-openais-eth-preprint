import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Absolute numerical precision at signed valuation levels, including
stored nonunits. These laws concern actual field elements, not formal
coefficient cancellations. -/

namespace Paper7.NumericalPrecision
variable {K : Type*} [Field K]
abbrev Val := AddValuation K (WithTop ℤ)

def At (v : Val (K:=K)) (r : ℤ) (x : K) : Prop := (r:WithTop ℤ)≤v x

def Error (v : Val (K:=K)) (r : ℤ) (stored exact : K) : Prop := At v r (stored-exact)

variable (v : Val (K:=K))

theorem at_mono {r s : ℤ} {x : K} (small : r≤s) (h : At v s x) : At v r x :=
  (WithTop.coe_le_coe.mpr small).trans h

theorem at_zero (r : ℤ) : At v r 0 := by simp [At]

theorem at_add {r : ℤ} {x y : K} (hx : At v r x) (hy : At v r y) : At v r (x+y) :=
  (le_min hx hy).trans (v.map_add x y)

theorem at_neg {r : ℤ} {x : K} (hx : At v r x) : At v r (-x) := by
  simpa only [At,v.map_neg] using hx

theorem at_mul {r s : ℤ} {x y : K} (hx : At v r x) (hy : At v s y) : At v (r+s) (x*y) := by
  unfold At at *
  rw [v.map_mul,WithTop.coe_add]
  exact add_le_add hx hy

theorem at_div {r s : ℤ} {x y : K} (hx : At v r x) (hy : v y=(s:WithTop ℤ)) : At v (r-s) (x/y) := by
  rw [div_eq_mul_inv]
  have inverse:At v (-s) y⁻¹:=by simp only [At,v.map_inv,hy,WithTop.LinearOrderedAddCommGroup.coe_neg,le_refl]
  simpa only [sub_eq_add_neg] using at_mul v hx inverse

theorem error_mono {r s : ℤ} {x y : K} (small : r≤s) (h : Error v s x y) : Error v r x y :=
  at_mono v small h

theorem error_refl (r : ℤ) (x : K) : Error v r x x := by simp [Error,At]

theorem error_symm {r : ℤ} {x y : K} (h : Error v r x y) : Error v r y x := by
  simpa only [Error,At,v.map_sub_swap] using h

theorem error_trans {r : ℤ} {x y z : K} (hxy : Error v r x y) (hyz : Error v r y z) :
    Error v r x z := by
  have h:=at_add v hxy hyz
  simpa only [sub_add_sub_cancel] using h

theorem stored_lower {r l : ℤ} {stored exact : K} (low : At v l exact)
    (floor : l≤r) (accuracy : Error v r stored exact) : At v l stored := by
  have h:=at_add v (error_mono v floor accuracy) low
  simpa only [sub_add_cancel] using h

theorem stored_valuation {r s : ℤ} {stored exact : K} (value : v exact=(s:WithTop ℤ))
    (strict : s<r) (accuracy : Error v r stored exact) : v stored=(s:WithTop ℤ) := by
  apply (v.map_eq_of_lt_sub ?_).trans value
  rw [value]
  exact (WithTop.coe_lt_coe.mpr strict).trans_le accuracy

theorem add_error {rx ry : ℤ} {xh x yh y : K}
    (hx : Error v rx xh x) (hy : Error v ry yh y) : Error v (min rx ry) (xh+yh) (x+y) := by
  have h:=at_add v (error_mono v (min_le_left ..) hx) (error_mono v (min_le_right ..) hy)
  unfold Error
  convert h using 1; ring

theorem sub_error {rx ry : ℤ} {xh x yh y : K}
    (hx : Error v rx xh x) (hy : Error v ry yh y) : Error v (min rx ry) (xh-yh) (x-y) := by
  have h:=at_add v (error_mono v (min_le_left ..) hx)
    (at_neg v (error_mono v (min_le_right ..) hy))
  unfold Error
  convert h using 1; ring

theorem mul_error {rx ry lx ly : ℤ} {xh x yh y : K}
    (hx : Error v rx xh x) (hy : Error v ry yh y)
    (lowX : At v lx x) (lowY : At v ly y) (floorY : ly≤ry) :
    Error v (min (rx+ly) (ry+lx)) (xh*yh) (x*y) := by
  have first:=at_mul v hx (stored_lower v lowY floorY hy)
  have second:=at_mul v lowX hy
  have h:=at_add v (at_mono v (min_le_left ..) first)
    (at_mono v (show min (rx+ly) (ry+lx)≤lx+ry by omega) second)
  unfold Error
  convert h using 1; ring

theorem div_error {rx ry lx s : ℤ} {xh x yh y : K}
    (hx : Error v rx xh x) (hy : Error v ry yh y)
    (lowX : At v lx x) (denominator : v y=(s:WithTop ℤ)) (strict : s<ry) :
    Error v (min (rx-s) (lx+ry-2*s)) (xh/yh) (x/y) := by
  have stored:=stored_valuation v denominator strict hy
  have yn:y≠0:=by intro zero;simp [zero] at denominator
  have yhn:yh≠0:=by intro zero;simp [zero] at stored
  have first:=at_div v hx stored
  have product:v (y*yh)=((2*s:ℤ):WithTop ℤ):=by rw [v.map_mul,denominator,stored];norm_cast;ring
  have second:=at_mul v lowX (at_div v (error_symm v hy) product)
  have h:=at_add v (at_mono v (min_le_left ..) first)
    (at_mono v (show min (rx-s) (lx+ry-2*s)≤lx+(ry-2*s) by omega) second)
  have identity:xh/yh-x/y=(xh-x)/yh+x*((y-yh)/(y*yh)):=by field_simp;ring
  unfold Error
  rw [identity]
  exact h

theorem rounded {raw exact stored : K} {r s : ℤ}
    (round : Error v r stored raw) (operation : Error v s raw exact) :
    Error v (min r s) stored exact :=
  error_trans v (error_mono v (min_le_left ..) round) (error_mono v (min_le_right ..) operation)

#print axioms mul_error
#print axioms div_error
#print axioms rounded
end Paper7.NumericalPrecision
