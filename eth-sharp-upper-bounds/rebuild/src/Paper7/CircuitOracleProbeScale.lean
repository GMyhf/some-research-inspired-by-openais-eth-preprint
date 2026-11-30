import Paper7.CircuitOracleCountScheme

/-! Geometric summation on the actual logarithm of the written query
length. The coefficient of t^beta is retained for every real beta>0. -/

namespace Paper7.CircuitLanguages.Relativized.Probes

noncomputable def logSize (N : ℕ) : ℝ := Real.logb 2 ((max N 1:ℕ):ℝ)

theorem log_pos (N : ℕ) : 0≤logSize N :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.le_max_right N 1)

theorem log_mono {a b : ℕ} (small : a≤b) : logSize a≤logSize b := by
  apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0<max a 1 by omega))
  exact_mod_cast max_le_max_right 1 small

theorem size_power (N : ℕ) : (N:ℝ)≤(2:ℝ)^logSize N := by
  rw [logSize,Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (show 0<max N 1 by omega))]
  exact_mod_cast Nat.le_max_left N 1

theorem half_log {a b : ℕ} (fit : a^2≤b) : logSize a≤logSize b/2 := by
  have bound : (max a 1)^2≤max b 1 := by
    rcases le_total a 1 with h|h
    · simp [max_eq_right h]
    · rw [max_eq_left h]
      exact fit.trans (Nat.le_max_left b 1)
  have z : (0:ℝ)<((max a 1:ℕ):ℝ)^2 := by
    have p : (0:ℝ)<((max a 1:ℕ):ℝ) := by exact_mod_cast (show 0<max a 1 by omega)
    positivity
  have logs := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) z (by exact_mod_cast bound : ((max a 1:ℕ):ℝ)^2≤((max b 1:ℕ):ℝ))
  rw [Real.logb_pow] at logs
  norm_num at logs
  unfold logSize
  push_cast
  linarith

theorem exp_le_log {s Q : ℕ} (fit : 2^s≤Q) : (s:ℝ)≤logSize Q := by
  have p : (0:ℝ)<(2:ℝ)^s := by positivity
  have z := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) p
    (show (2:ℝ)^s≤((max Q 1:ℕ):ℝ) by exact_mod_cast fit.trans (Nat.le_max_left Q 1))
  simpa [logSize,Real.logb_pow] using z

noncomputable def potential (β t : ℝ) := t^β/(1-2^(-β))+2*t

theorem denominator {β : ℝ} (hb : 0<β) : 0<1-(2:ℝ)^(-β) := by
  have p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (show -β<0 by linarith)
  simp only [Real.rpow_zero] at p
  linarith

theorem pot_nonneg {β t : ℝ} (hb : 0<β) (ht : 0≤t) : 0≤potential β t :=
  add_nonneg (div_nonneg (Real.rpow_nonneg ht _) (denominator hb).le) (by positivity)

theorem pot_mono {β t u : ℝ} (hb : 0<β) (ht : 0≤t) (h : t≤u) : potential β t≤potential β u :=
  add_le_add (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht h hb.le) (denominator hb).le)
    (mul_le_mul_of_nonneg_left h (by norm_num))

theorem geometric {β t : ℝ} (hb : 0<β) (ht : 0≤t) :
    t^β+t+potential β (t/2)=potential β t := by
  have scaled : (t/2)^β=t^β*(2:ℝ)^(-β) := by
    rw [Real.div_rpow ht (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_eq_mul_inv]
  unfold potential
  rw [scaled]
  have nz := (denominator hb).ne'
  field_simp [nz]
  ring

end Paper7.CircuitLanguages.Relativized.Probes
#print axioms Paper7.CircuitLanguages.Relativized.Probes.geometric
