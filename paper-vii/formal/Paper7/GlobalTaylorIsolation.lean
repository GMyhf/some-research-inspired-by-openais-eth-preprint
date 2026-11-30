import Paper7.GlobalTaylorDyadic
import Mathlib.Algebra.Order.Ring.Cast

/-! Clearing a known reduced denominator turns a rational coefficient
discrepancy into an integer. A nonzero integer at valuation k has ordinary
absolute value at least 2^k; the odd part of the denominator gives exactly
the stated strict height threshold. -/
noncomputable section
namespace Paper7.GlobalTaylor.Dyadic
open NumericalPrecision

def oddPart (q:ℕ):ℕ:=q/2^padicValNat 2 q
theorem split_two (q:ℕ):q=2^padicValNat 2 q*oddPart q:=(Nat.mul_div_cancel' pow_padicValNat_dvd).symm

theorem integer_gap (z:ℤ) (nz:z≠0) (k:ℕ) (v:At rational k (z:ℚ)):(2:ℚ)^k≤|(z:ℚ)|:=by
  have ne_:z.natAbs≠0:=Int.natAbs_ne_zero.mpr nz
  change ((k:ℤ):WithTop ℤ)≤rational (z:ℚ) at v
  rw [rational_value _ (by exact_mod_cast nz),padicValRat.of_int] at v
  have le:k≤padicValNat 2 z.natAbs:=by exact_mod_cast (WithTop.coe_le_coe.mp v : (k:ℤ)≤(padicValInt 2 z:ℤ))
  have h:=Nat.le_of_dvd (Nat.pos_of_ne_zero ne_) ((padicValNat_dvd_iff_le ne_).mpr le)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs] using (Nat.cast_le (α:=ℚ)).mpr h

theorem clear_integer (c:ℚ) (q:ℕ) (div:c.den∣q):∃z:ℤ,(z:ℚ)=c*(q:ℚ):=by
  obtain ⟨t,eq_⟩:=div
  refine ⟨c.num*(t:ℤ),?_⟩;rw [eq_,Nat.cast_mul,←mul_assoc,Rat.mul_den_eq_num,Int.cast_mul,Int.cast_natCast]

theorem isolate (c:ℚ) (t:ℤ) (q o e d k:ℕ) (qpos:0<q) (split:q=2^e*o)
    (valuation:At rational e (q:ℚ)) (den:c.den∣q^d) (M H:ℚ) (lim:|c|≤M) (target:|(t:ℚ)|≤H)
    (strict:(o:ℚ)^d*(M+H)<(2:ℚ)^k) (cong:Error rational k c (t:ℚ)):c=(t:ℚ):=by
  obtain ⟨z,clear_⟩:=clear_integer c (q^d) den
  let n:=z-t*(q:ℤ)^d
  have eq_:(n:ℚ)=(c-(t:ℚ))*(q:ℚ)^d:=by
    dsimp [n];push_cast;rw [clear_];push_cast;ring
  by_contra ne_
  have nz:n≠0:=by
    intro no;rw [no,Int.cast_zero] at eq_;exact (mul_ne_zero (sub_ne_zero.mpr ne_) (pow_ne_zero _ (by exact_mod_cast qpos.ne'))) eq_.symm
  have bound:=at_mul rational cong (whole_pow rational valuation d)
  have priced:At rational ((k+e*d:ℕ):ℤ) (n:ℚ):=by
    rw [eq_];convert bound using 1;push_cast;ring
  have gap:=integer_gap n nz _ priced
  have scale:(q:ℚ)^d=(2:ℚ)^(e*d)*(o:ℚ)^d:=by rw [split,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,pow_mul]
  have upper:|c-(t:ℚ)|≤M+H:=(abs_sub ..).trans (add_le_add lim target)
  rw [eq_,abs_mul,abs_of_nonneg (by positivity : 0≤(q:ℚ)^d),scale,pow_add] at gap
  have counter:=mul_lt_mul_of_pos_right strict (by positivity:0<(2:ℚ)^(e*d))
  have monot:=mul_le_mul_of_nonneg_right upper (by positivity:0≤(2:ℚ)^(e*d)*(o:ℚ)^d)
  linarith only [gap,counter,monot]

end Paper7.GlobalTaylor.Dyadic
#print axioms Paper7.GlobalTaylor.Dyadic.isolate
