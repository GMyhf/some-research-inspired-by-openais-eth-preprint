import Paper7.GraphExactThreeRescale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Polynomially related sizes in either direction preserve the log-squared
arithmetic exponent. Its full growth is little-o of the published exponent. -/
namespace Paper7.EscapeSparse
open Filter Asymptotics
open scoped Topology
open GraphExactThree (rate)
noncomputable def rowTime (s:ℝ):=s/Real.sqrt (Real.log s)

theorem compare {x y:ℝ} (a b:ℕ) (ha:0<a) (hx:0<x) (hy:0<y)
    (lx:1≤Real.log (Real.log x)) (ly:1≤Real.log (Real.log y))
    (px:1<Real.log x) (py:1<Real.log y) (xy:x≤y^a) (yx:y≤x^b):
    rate y≤((b:ℝ)*(Real.log a+1))^2*rate x:=by
  have la:0≤Real.log (a:ℝ):=Real.log_nonneg (by exact_mod_cast ha)
  have posA:0<(a:ℝ):=by exact_mod_cast ha
  have xlog:=Real.log_le_log hx xy
  have ylog:=Real.log_le_log hy yx
  rw [Real.log_pow] at xlog ylog
  have lxpos:0<Real.log x:=by linarith
  have lypos:0<Real.log y:=by linarith
  have nested:=Real.log_le_log lxpos xlog
  rw [Real.log_mul posA.ne' lypos.ne'] at nested
  have upper:Real.log (Real.log x)≤(Real.log a+1)*Real.log (Real.log y):=by
    nlinarith only [nested,mul_nonneg la (sub_nonneg.mpr ly)]
  have frac:Real.log y/Real.log (Real.log y)≤
      ((b:ℝ)*(Real.log a+1))*(Real.log x/Real.log (Real.log x)):=by
    rw [mul_div_assoc',le_div_iff₀ (by linarith),div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    calc
      _ ≤ ((b:ℝ)*Real.log x)*((Real.log a+1)*Real.log (Real.log y)):=
        mul_le_mul ylog upper (by linarith) (by positivity)
      _=_:=by ring
  have sq:=pow_le_pow_left₀ (div_nonneg lypos.le (by linarith)) frac 2
  simpa only [div_pow,mul_pow,rate] using sq

theorem little:rate =o[atTop] rowTime:=by
  apply IsLittleO.of_bound
  intro c hc
  have ll:=Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n:=3)).bound hc,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ll.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with x h logx loglogx positive
  change 1≤Real.log (Real.log x) at loglogx
  have hlog:0<Real.log x:=by linarith
  have sr:0<Real.sqrt (Real.log x):=Real.sqrt_pos.mpr hlog
  have small:rate x≤(Real.log x)^2:= by
    unfold rate
    exact div_le_self (sq_nonneg _) (by nlinarith only [loglogx,sq_nonneg (Real.log (Real.log x)-1)])
  change ‖rate x‖≤c*‖x/Real.sqrt (Real.log x)‖
  change ‖Real.log x^3‖≤c*‖x‖ at h
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hlog.le _),Real.norm_eq_abs,abs_of_pos positive] at h
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤rate x from div_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.norm_eq_abs,abs_of_pos (div_pos positive sr),←mul_div_assoc,le_div_iff₀ sr]
  have sqr:Real.sqrt (Real.log x)≤Real.log x:=Real.sqrt_le_iff.mpr ⟨hlog.le,by nlinarith only [mul_nonneg hlog.le (sub_nonneg.mpr logx)]⟩
  apply (mul_le_mul small sqr sr.le (sq_nonneg _)).trans
  simpa only [pow_succ] using h

variable {s fee gates:ℕ→ℕ}
theorem size_tends (a:ℕ) (size:∀ᶠ n:ℕ in atTop,n≤s n^a):Tendsto s atTop atTop:=by
  apply tendsto_atTop.2
  intro l
  filter_upwards [size,eventually_ge_atTop (l^a+1)] with n sz lower
  by_contra! no
  have bound:=Nat.pow_le_pow_left no.le a
  omega

theorem original_scale (a b d:ℕ) (ha:0<a) (hb:0<b) (c:ℝ) (hc:0<c)
    (size:∀ᶠ n:ℕ in atTop,n≤s n^a ∧ s n≤n^b)
    (cost:∀ᶠ n:ℕ in atTop,fee n≤n^d) (lower:∀ᶠ n:ℕ in atTop,Real.exp (c*rate n)≤(fee n:ℝ)*gates n):
    let K:=((b:ℝ)*(Real.log a+1))^2
    (∀ᶠ n:ℕ in atTop,rate (s n)≤K*rate n ∧ rate n≤((a:ℝ)*(Real.log b+1))^2*rate (s n)) ∧
    (∀ᶠ n:ℕ in atTop,Real.exp (c/(2*K)*rate (s n))≤gates n) ∧
    (fun n=>rate (s n)) =o[atTop] (fun n=>rowTime (s n)):=by
  let K:=((b:ℝ)*(Real.log a+1))^2
  have tN:=tendsto_natCast_atTop_atTop (R:=ℝ)
  have tS:=tN.comp (size_tends a (size.mono (fun n h=>h.1)))
  have lN:=Real.tendsto_log_atTop.comp tN
  have lS:=Real.tendsto_log_atTop.comp tS
  have compare_:∀ᶠ n:ℕ in atTop,rate (s n)≤K*rate n ∧ rate n≤((a:ℝ)*(Real.log b+1))^2*rate (s n):=by
    filter_upwards [size,tN.eventually_gt_atTop 0,tS.eventually_gt_atTop 0,lN.eventually_gt_atTop 1,
      lS.eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp lN).eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp lS).eventually_ge_atTop 1] with n sz pN pS bN bS llN llS
    have A:(n:ℝ)≤(s n:ℝ)^a:=by exact_mod_cast sz.1
    have B:(s n:ℝ)≤(n:ℝ)^b:=by exact_mod_cast sz.2
    exact ⟨compare a b ha pN pS llN llS bN bS A B,compare b a hb pS pN llS llN bS bN B A⟩
  refine ⟨compare_,?_,little.comp_tendsto tS⟩
  filter_upwards [compare_,cost,lower,GraphExactThree.absorption c hc d,eventually_ge_atTop 1] with n
    cmp priced lb absorbed one
  have pos:0<(n:ℝ)^d:=by exact_mod_cast Nat.pow_pos one
  have haR:0≤Real.log (a:ℝ):=Real.log_nonneg (by exact_mod_cast ha)
  have Kpos:0<K:=by dsimp [K];positivity
  have ab: Real.exp (c/2*rate n)≤gates n:=(mul_le_mul_iff_right₀ pos).mp
    (absorbed.trans (lb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast priced) (by positivity))))
  apply (Real.exp_le_exp.mpr _).trans ab
  calc
    _≤c/(2*K)*(K*rate n):=mul_le_mul_of_nonneg_left cmp.1 (by positivity)
    _=c/2*rate n:=by field_simp
end Paper7.EscapeSparse
#print axioms Paper7.EscapeSparse.original_scale
