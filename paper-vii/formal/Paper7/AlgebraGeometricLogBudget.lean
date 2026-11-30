import Paper7.AlgebraGeometric
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Explicit precision in equation (3) of the nonunit-division
barrier. The bound is for the actual finite binomial tail from (1).
It is strict with the original floor, including when its argument
is an integer. -/
noncomputable section
namespace Paper7.SmallBall.GeometricBudget
open Real
theorem root_bound (u:ℚ) (r:ℝ) (sqrt_eq:(u:ℝ)=r^2) (hr:0≤r) (upper:r≤1) (d t:ℕ):
    (exactTail u d t:ℝ)≤(1+r)^d*r^t:=by
  have pos:0≤(u:ℝ):=sqrt_eq ▸ sq_nonneg _
  have rem:0≤1-(u:ℝ):=by rw [sqrt_eq];nlinarith [mul_nonneg (sub_nonneg.mpr upper) (show 0≤1+r by linarith)]
  have top:∀k:ℕ,(1:ℝ)≤(1+r)^k:=fun _=>one_le_pow₀ (show (1:ℝ)≤1+r by linarith)
  induction d generalizing t with
  | zero=>cases t <;>simp [exactTail,pow_nonneg hr]
  | succ d ih=>
    induction t with
    | zero=>simpa [exactTail] using top (d+1)
    | succ t prev=>
      rw [exactTail_succ,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
      calc _≤(u:ℝ)*((1+r)^(d+1)*r^t)+(1-(u:ℝ))*((1+r)^d*r^(t+1)):=
             add_le_add (mul_le_mul_of_nonneg_left prev pos) (mul_le_mul_of_nonneg_left (ih _) rem)
           _=(1+r)^(d+1)*r^(t+1):=by rw [sqrt_eq];simp only [pow_succ];ring

def logAmount (q d J:ℕ):ℝ:=
  2*Real.logb q J+2*(d:ℝ)*Real.logb q (1+(q:ℝ)^(-(1/2):ℝ))
def threshold (q d J:ℕ):ℕ:=1+⌊logAmount q d J⌋₊

theorem budget {q J:ℕ} (hq:2≤q) (hJ:0<J) (d:ℕ):
    (J:ℚ)*exactTail (q:ℚ)⁻¹ d (threshold q d J)<1:=by
  let a:ℝ:=Real.sqrt (q:ℝ);let r:=a⁻¹
  have q1:1<(q:ℝ):=by exact_mod_cast (show 1<q by omega)
  have ja:0<(J:ℝ):=by exact_mod_cast hJ
  have nonneg:0≤(q:ℝ):=by positivity
  have one:1<a:=by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one q1
  have ap:0<a:=zero_lt_one.trans one
  have positive:0<r:=inv_pos.mpr ap
  have small:r≤1:=by exact (inv_le_one₀ ap).mpr one.le
  have sqrtq:((q:ℚ)⁻¹:ℝ)=r^2:=by
    change ((q:ℝ)⁻¹)=(Real.sqrt (q:ℝ))⁻¹^2
    rw [inv_pow,Real.sq_sqrt nonneg]
  have half:(q:ℝ)^(-(1/2):ℝ)=r:=by rw [Real.rpow_neg nonneg,←Real.sqrt_eq_rpow]
  have jr:0<(J:ℝ)*(1+r)^d:=by positivity
  have same:Real.logb a ((J:ℝ)*(1+r)^d)=logAmount q d J:=by
    rw [Real.logb_mul ja.ne' (pow_pos (by linarith) d).ne',Real.logb_pow,logAmount,half]
    have eq (x:ℝ):Real.logb a x=2*Real.logb q x:=by
      unfold Real.logb a;rw [Real.log_sqrt nonneg];ring
    rw [eq,eq];ring
  have th:Real.logb a ((J:ℝ)*(1+r)^d)<(threshold q d J:ℝ):=by
    rw [same,threshold,Nat.cast_add,Nat.cast_one,add_comm]
    exact Nat.lt_floor_add_one _
  have lt_:(J:ℝ)*(1+r)^d<a^threshold q d J:=by
    have rpow:=(Real.logb_lt_iff_lt_rpow one jr).mp th
    rwa [Real.rpow_natCast] at rpow
  have next:(J:ℝ)*((1+r)^d*r^threshold q d J)<1:=by
    rw [←mul_assoc,show r^threshold q d J=(a^threshold q d J)⁻¹ from inv_pow ..,←div_eq_mul_inv]
    exact (div_lt_one (pow_pos ap _)).mpr lt_
  have e:=root_bound (q:ℚ)⁻¹ r (by push_cast;exact sqrtq) positive.le small d (threshold q d J)
  have result:=(mul_le_mul_of_nonneg_left e ja.le).trans_lt next
  exact_mod_cast result
end Paper7.SmallBall.GeometricBudget
#print axioms Paper7.SmallBall.GeometricBudget.budget
