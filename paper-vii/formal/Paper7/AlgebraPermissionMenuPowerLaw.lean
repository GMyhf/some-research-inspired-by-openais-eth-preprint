import Paper7.AlgebraPermissionMenuSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The power-law menu sizes printed in the source satisfy the actual
square-log condition even with any fixed positive exponent slack. -/
namespace Paper7.PermissionMenuPowerLaw
open Filter Real Asymptotics PermissionMenuSchedule
open scoped Topology

theorem square_log (L q:ℕ→ℕ)(δ:ℝ)(slack:0<δ)
    (length_:∀ᶠ n:ℕ in atTop,(L n:ℝ)≤(n:ℝ)^(1/2-δ))
    (width:(fun n:ℕ=>(q n:ℝ))=O[atTop](fun n:ℕ=>Real.log (n:ℝ))):
    (fun n:ℕ=>load (L n) (q n))=o[atTop](fun n:ℕ=>(n:ℝ)):=by
  have nat_:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  obtain ⟨c,cp,covers⟩:=width.exists_pos
  have slow:∀ᶠ n:ℕ in atTop,(q n:ℝ)≤(n:ℝ):=by
    have negligible:=width.trans_isLittleO (isLittleO_log_id_atTop.comp_tendsto nat_)
    filter_upwards [negligible.bound (show (0:ℝ)<1 by norm_num)] with n hn
    simpa using hn
  have logs:= (isLittleO_log_rpow_rpow_atTop 2 (show 0<2*δ by positivity)).comp_tendsto nat_
  apply IsLittleO.of_bound
  intro ε eps
  have cx:0<ε/(3*c):=div_pos eps (by positivity)
  filter_upwards [length_,covers.bound,slow,logs.bound cx,eventually_ge_atTop 2] with n lp qw qsmall hlog nh
  let x:ℝ:=n
  have xn:2≤x:=by change (2:ℝ)≤(n:ℝ);exact_mod_cast nh
  have xp:0<x:=by linarith
  have one:1≤x:=by linarith
  have logpos:0≤log x:=log_nonneg one
  have ls:(L n:ℝ)≤x:=
    lp.trans ((rpow_le_rpow_of_exponent_le one (show 1/2-δ≤1 by linarith)).trans_eq (rpow_one _))
  have ln:Real.log (2+(L n:ℝ)*q n)≤3*Real.log x:=by
    have product: (L n:ℝ)*q n≤x*x:=mul_le_mul ls qsmall (Nat.cast_nonneg _) xp.le
    have cap:2+(L n:ℝ)*q n≤x^3:=by nlinarith only [product,xn,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr xn),sq_nonneg (x-1)]
    exact (log_le_log (by positivity) cap).trans_eq (by rw [Real.log_pow];norm_num)
  have actual:(q n:ℝ)≤c*log x:=by
    change ‖(q n:ℝ)‖≤c*‖log x‖ at qw
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg logpos] using qw
  have logs_: (log x)^2≤ε/(3*c)*x^(2*δ):=by
    change ‖Real.log x^(2:ℝ)‖≤ε/(3*c)*‖x^(2*δ)‖ at hlog
    simpa only [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg xp.le _)] using hlog
  have squares:(L n:ℝ)^2≤x^(1-2*δ):=by
    refine ((sq_le_sq₀ (Nat.cast_nonneg _) (Real.rpow_nonneg xp.le _)).mpr lp).trans_eq ?_
    rw [←Real.rpow_two,←Real.rpow_mul xp.le];congr 1;ring
  have lp0:0≤log (2+(L n:ℝ)*q n):=log_nonneg (by
    have t:(0:ℝ)≤(L n:ℝ)*q n:=by positivity
    linarith)
  have major:(L n:ℝ)^2*q n*log (2+(L n:ℝ)*q n)≤x^(1-2*δ)*(c*log x)*(3*log x):=by
    exact mul_le_mul (mul_le_mul squares actual (Nat.cast_nonneg _) (rpow_nonneg xp.le _)) ln lp0 (by positivity)
  have powers:x^(1-2*δ)*x^(2*δ)=x:=by rw [←Real.rpow_add xp,sub_add_cancel,Real.rpow_one]
  change ‖(L n:ℝ)^2*q n*log (2+(L n:ℝ)*q n)‖≤ε*‖x‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg xp.le]
  refine major.trans ?_
  calc
    _=x^(1-2*δ)*(3*c)*(log x)^2:=by ring
    _≤x^(1-2*δ)*(3*c)*(ε/(3*c)*x^(2*δ)):=mul_le_mul_of_nonneg_left logs_ (by positivity)
    _=ε*(x^(1-2*δ)*x^(2*δ)):=by field_simp
    _=ε*x:=congrArg (ε*·) powers

theorem ready_at (L q:ℕ→ℕ)(δ:ℝ)(slack:0<δ)
    (length_:∀ᶠ n:ℕ in atTop,(L n:ℝ)≤(n:ℝ)^(1/2-δ))
    (width:(fun n:ℕ=>(q n:ℝ))=O[atTop](fun n:ℕ=>Real.log (n:ℝ))):
    ∀ᶠ n:ℕ in atTop,ready n (L n) (q n):=eventually_ready L q (square_log L q δ slack length_ width)

#print axioms square_log
#print axioms ready_at
end Paper7.PermissionMenuPowerLaw
