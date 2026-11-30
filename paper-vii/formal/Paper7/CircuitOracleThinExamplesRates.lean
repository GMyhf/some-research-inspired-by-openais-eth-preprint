import Paper7.CircuitOracleThinExamplesLog

namespace Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
open Filter Asymptotics

theorem root_mono : Monotone root:=by
  intro n m le
  apply (Fields.minima 1 (height n)).2
  exact (monotone_height le).trans (Fields.minima 1 (height m)).1
theorem root_large:Tendsto root atTop atTop:=by
  apply tendsto_atTop.2;intro b
  filter_upwards [height_large.eventually_ge_atTop (b^2+1)] with n big
  have H:height n≤(root n)^2:=(Fields.minima 1 _).1
  by_contra! small;nlinarith [Nat.pow_le_pow_left small.le 2]

theorem square_log:(fun n : ℕ=>Real.log ((n:ℝ)+2)) =o[atTop] (fun n=>(square n:ℝ)):=by
  apply IsLittleO.of_bound;intro c pos
  obtain ⟨B,cap⟩:=exists_nat_gt (Real.log 2/c)
  filter_upwards [height_large.eventually_ge_atTop B] with n large
  have gap : Real.log 2≤c*(height n:ℝ):=by
    have le : (B:ℝ)≤height n:=by exact_mod_cast large
    have H:Real.log 2<c*(B:ℝ):=by have:Real.log 2<B*c:=(div_lt_iff₀ pos).mp cap;linarith
    exact H.le.trans (mul_le_mul_of_nonneg_left le pos.le)
  have nonneg : 0≤Real.log ((n:ℝ)+2):=Real.log_nonneg (by have:=Nat.cast_nonneg (α:=ℝ) n;linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg nonneg,square,Nat.cast_pow,abs_of_nonneg (sq_nonneg (height n:ℝ))]
  apply (lower_log n).trans
  nlinarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) (height n))]
theorem exponential_log:(fun n : ℕ=>Real.log ((n:ℝ)+2)) =o[atTop] (fun n=>(exponential n:ℝ)):=by
  have tiny : (fun i : ℕ=>(i:ℝ)^2) =o[atTop] (fun i=>(2:ℝ)^i):=
    isLittleO_pow_const_const_pow_of_one_lt 2 (by norm_num)
  have H:=(tiny.comp_tendsto root_large).const_mul_left (Real.log 2)
  apply ReductionLanguages.nonnegative_part (by simpa only [Function.comp_apply,exponential,Nat.cast_pow,Nat.cast_ofNat] using H)
  · exact Eventually.of_forall (fun n=>Real.log_nonneg (by have:=Nat.cast_nonneg (α:=ℝ) n;linarith))
  · apply Eventually.of_forall;intro n
    have R:(height n:ℝ)≤(root n:ℝ)^2:=by exact_mod_cast (Fields.minima 1 (height n)).1
    exact (lower_log n).trans ((mul_le_mul_of_nonneg_right R (Real.log_nonneg (by norm_num))).trans_eq (mul_comm ..))

theorem square_sub (ε : ℝ) (pos : 0<ε):∀ᶠn : ℕ in atTop,(square (n^2):ℝ)≤(n:ℝ)^ε:=by
  have small:=(height_subpower (ε/2) (by linarith)).bound (by norm_num : 0<(1/2:ℝ))
  filter_upwards [small,eventually_ge_atTop 1] with n tight one
  have base:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (Real.rpow_nonneg base.le _)] at tight
  have e:(height (n^2):ℝ)≤(n:ℝ)^(ε/2):=by
    have H: (height (n^2):ℝ)≤2*(height n:ℝ):=by exact_mod_cast height_square n
    linarith
  have eq:=Real.rpow_add base (ε/2) (ε/2);rw [show ε/2+ε/2=ε by ring] at eq
  rw [eq,←sq,square,Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) e 2

end Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples.square_sub

