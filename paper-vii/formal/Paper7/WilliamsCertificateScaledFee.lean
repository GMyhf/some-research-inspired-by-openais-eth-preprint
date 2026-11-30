import Paper7.WilliamsCertificatePolynomialFee
import Paper7.ReductionPolynomialOverhead

namespace Paper7.WilliamsCertificate
open ReductionLanguages CircuitLanguages.Preparation.CountCompiler.ExactWidth Filter
theorem zero_rate:Sublinear (fun _=>0):=by unfold Sublinear;simpa only [Nat.cast_zero] using ReductionCalls.constant_small 0
theorem poly_floor {P:ℕ→ℕ} (p:PolyBound P) {J:ℕ} (pos:0<J):
    ∀ᶠn:ℕ in atTop,P n≤2^(n/J):=by
  obtain ⟨c,d,h⟩:=p;let δ:ℝ:=1/(2*(J:ℝ))
  have jp:(0:ℝ)<J:=by exact_mod_cast pos
  have yes:0<δ:=by dsimp [δ];positivity
  filter_upwards [arbitrary_fee c d 1 (fun _=>0) zero_rate δ yes,eventually_ge_atTop J] with n small large
  have q:1≤n/J:=Nat.div_pos large pos
  have rem_:n%J<J:=Nat.mod_lt _ pos
  have total:=Nat.mod_add_div n J
  have double:n≤2*J*(n/J):=by nlinarith [Nat.mul_le_mul_left J q]
  have rat:(n:ℝ)≤2*(J:ℝ)*((n/J:ℕ):ℝ):=by exact_mod_cast double
  have cap:δ*n≤((n/J:ℕ):ℝ):=by dsimp [δ];rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)];nlinarith
  have lower:(P n:ℝ)≤(c*(n^1+1)^d*2^(0:ℕ):ℕ):=by exact_mod_cast (by simpa only [pow_one,pow_zero,mul_one] using h n : P n≤c*(n^1+1)^d*2^(0:ℕ))
  have final_:=(lower.trans small).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) cap)
  rw [Real.rpow_natCast] at final_;exact_mod_cast final_

theorem eps_width (A:ℕ) (ap:0<A) (f:ℕ→ℕ) (sub:Sublinear f) (J:ℕ) (jp:0<J):
    ∀ᶠn:ℕ in atTop,f (width A n)≤n/J:=by
  let C:=2*A+3;let δ:ℝ:=1/((J:ℝ)*(2*C))
  have cj:(0:ℝ)<J:=by exact_mod_cast jp
  have cp:0<C:=by dsimp [C];omega
  have cr:(0:ℝ)<C:=by exact_mod_cast cp
  have pos:0<δ:=by dsimp [δ];positivity
  obtain ⟨N,rate⟩:=eventually_atTop.mp (sub.bound pos)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n high one
  obtain ⟨lo,_,hi⟩:=widthBounds A n ap;let w:=width A n
  have small:=rate w ((high.trans (Nat.le_succ _)).trans lo)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at small
  have step_:(w:ℝ)≤(C:ℝ)*(n+1):=by exact_mod_cast hi
  have rn:(1:ℝ)≤n:=by exact_mod_cast one
  have scaled:(f w:ℝ)*(J:ℝ)*(2*C)≤w:=by
    change (f w:ℝ)≤1/((J:ℝ)*(2*C))*(w:ℝ) at small
    rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)] at small;nlinarith
  have cover:(f w:ℝ)*J≤n:=by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2*C by positivity)).mp
    nlinarith [mul_le_mul_of_nonneg_left rn cr.le]
  exact (Nat.le_div_iff_mul_le jp).mpr (by exact_mod_cast cover)

theorem squeezed (K d L:ℕ) (lp:0<L):∃J:ℕ,0<J ∧ ∀H R:ℕ,∀ᶠn:ℕ in atTop,
    K*(R+n+2^(n/J+H)+1)^d≤2^(n/L):=by
  let J:=2*L*(d+1)
  have jp:0<J:=by dsimp [J];positivity
  refine ⟨J,jp,?_⟩;intro H R
  let F:=fun n:ℕ=>R+n+1
  have poly:PolyBound F:=((PolyBound.constant R).add PolyBound.identity).add (PolyBound.constant 1)
  filter_upwards [poly_floor poly jp,eventually_ge_atTop (J*(K+d*(H+1)+1))] with n fit big
  let m:=n/J
  have huge:K+d*(H+1)+1≤m:=(Nat.le_div_iff_mul_le jp).mpr (by simpa only [Nat.mul_comm] using big)
  have one:2^m≤2^(m+H):=Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right ..)
  have le:R+n+2^(m+H)+1≤2^((m+H)+1):=by rw [pow_succ];change R+n+1≤2^m at fit;omega
  have up:K*(R+n+2^(m+H)+1)^d≤2^(K+((m+H)+1)*d):=by
    calc K*(R+n+2^(m+H)+1)^d≤2^K*(2^((m+H)+1))^d:=Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left le d)
         _=2^(K+((m+H)+1)*d):=by rw [←pow_mul,←pow_add]
  apply up.trans;apply Nat.pow_le_pow_right Nat.zero_lt_two
  apply (Nat.le_div_iff_mul_le lp).mpr
  have md:m*J≤n:=Nat.div_mul_le_self n J
  have shrink:K+((m+H)+1)*d≤2*(d+1)*m:=by nlinarith
  exact (Nat.mul_le_mul_right L shrink).trans ((show 2*(d+1)*m*L=m*J from by unfold J;ring).le.trans md)
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.squeezed
#print axioms Paper7.WilliamsCertificate.eps_width
