import Paper7.CircuitOracleThinExamplesRates

namespace Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
open Filter Asymptotics

theorem root_fraction:(fun n : ℕ=>(root (n^2):ℝ)) =o[atTop] (fun n=>(height n:ℝ)):=by
  have r:(fun n : ℕ=>Real.sqrt (height n)) =o[atTop] (fun n=>(height n:ℝ)):=by
    simpa only [Function.comp_apply,Real.rpow_one,Real.sqrt_eq_rpow] using
      (ReductionLanguages.powers_small (by norm_num : (1/2:ℝ)<1)).comp_tendsto height_large
  have one:(fun _ : ℕ=>(1:ℝ)) =o[atTop] (fun n=>(height n:ℝ)):=by
    simpa only [Function.comp_apply,Real.rpow_one] using
      (ReductionLanguages.constant_power 1 1 (by norm_num)).comp_tendsto height_large
  apply ReductionLanguages.nonnegative_part ((r.const_mul_left 2).add one) (Eventually.of_forall (fun n=>Nat.cast_nonneg _))
  apply Eventually.of_forall;intro n
  have bound:(root (n^2):ℝ)<Real.sqrt (height (n^2))+1:=by
    have H:=Fields.root_upper 1 (height (n^2))
    simpa [root,Real.sqrt_eq_rpow,div_eq_mul_inv] using H
  have size_:(height (n^2):ℝ)≤2*(height n:ℝ):=by exact_mod_cast height_square n
  have sq:=Real.sqrt_le_sqrt size_
  rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ))] at sq
  have two:Real.sqrt (2:ℝ)≤2:=(Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  change (root (n^2):ℝ)≤2*Real.sqrt (height n)+1
  linarith [mul_le_mul_of_nonneg_right two (Real.sqrt_nonneg (height n))]
theorem input_log (n : ℕ) (h : 2≤n):(height n:ℝ)*Real.log 2≤3*Real.log (n:ℝ):=by
  have N:(2:ℝ)≤n:=by exact_mod_cast h
  have nz:(0:ℝ)<n:=by linarith
  have low:=Real.log_le_log (by norm_num : (0:ℝ)<2) N
  have high:=Real.log_le_log (by positivity : 0<(n:ℝ)+1) (show (n:ℝ)+1≤2*n by linarith)
  rw [Real.log_mul (by norm_num) nz.ne'] at high
  linarith [upper_log n]
theorem exponential_sub (ε : ℝ) (pos : 0<ε):∀ᶠn : ℕ in atTop,(exponential (n^2):ℝ)≤(n:ℝ)^ε:=by
  have small:=root_fraction.bound (show 0<ε/3 by linarith)
  filter_upwards [small,eventually_ge_atTop 2] with n tight enough
  simp only [Real.norm_eq_abs,Nat.abs_cast] at tight
  have H:=mul_le_mul_of_nonneg_right tight (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  have G:=mul_le_mul_of_nonneg_left (input_log n enough) (show 0≤ε/3 by linarith)
  change ((2^(root (n^2)):ℕ):ℝ)≤_
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ)),Real.exp_le_exp]
  nlinarith
theorem square_hypotheses : Hypotheses square:=
  ⟨fun n=>pow_pos (positive n) _,fun _ _ h=>Nat.pow_le_pow_left (monotone_height h) 2,square_log,square_sub⟩
theorem exponential_hypotheses : Hypotheses exponential:=
  ⟨fun _=>Nat.two_pow_pos _,fun _ _ h=>Nat.pow_le_pow_right (by decide) (root_mono h),exponential_log,exponential_sub⟩

end Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples.exponential_hypotheses
