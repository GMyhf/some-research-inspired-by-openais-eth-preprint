import Paper7.NormalBarrierFieldProtocol
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The finite inverse of the extension-field call lower bound, including
its triple-log correction at a constant call/constant error budget. -/

namespace Paper7.NormalBarrier.FieldProbe

theorem invert_queries (e m:ℕ) {g Q:ℝ} (gap:0<g) (low:g/survival e^m≤Q) :
    (m:ℝ)≤2^(e+1)*Real.log (Q/g) := by
  have qpos := lt_of_lt_of_le (div_pos gap (pow_pos (survival_pos e) m)) low
  have small : survival e≤Real.exp (-((2:ℝ)^(e+1))⁻¹) := by
    unfold survival; linarith only [Real.add_one_le_exp (-((2:ℝ)^(e+1))⁻¹)]
  have powSmall := pow_le_pow_left₀ (survival_pos e).le small m
  rw [←Real.exp_nat_mul] at powSmall
  have h := ((div_le_iff₀ (pow_pos (survival_pos e) m)).mp low).trans (mul_le_mul_of_nonneg_left powSmall qpos.le)
  let v := (m:ℝ)/(2:ℝ)^(e+1)
  have invExp : Real.exp ((m:ℝ)* -((2:ℝ)^(e+1))⁻¹)=(Real.exp v)⁻¹ := by
    rw [←Real.exp_neg]; congr 1; dsimp [v]; ring
  rw [invExp,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at h
  have qg := (le_div_iff₀ gap).mpr (by simpa [mul_comm] using h)
  have bound := (Real.le_log_iff_exp_le (div_pos qpos gap)).mpr qg
  exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^(e+1))).mp bound |>.trans_eq (mul_comm _ _)

theorem width_budget (w e:ℕ) (ep:0<e) {g Q:ℝ} (gap:0<g) (low:g/survival e^(w/Nat.clog 2 (e+1))≤Q) :
    (w:ℝ)<((2:ℝ)^(e+1)*Real.log (Q/g)+1)*(Nat.clog 2 (e+1):ℕ) := by
  let b := Nat.clog 2 (e+1)
  have bp : 0<b := Nat.clog_pos (by decide) (by omega)
  have whole := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self (w/b))
  have casted : (w:ℝ)<((w/b:ℕ)+1:ℝ)*(b:ℝ) := by exact_mod_cast whole
  exact casted.trans_le (mul_le_mul_of_nonneg_right (add_le_add_right (invert_queries e (w/b) gap low) _) (by positivity))

theorem triple_log (w e C:ℕ) (bound:w≤C*2^e*Nat.clog 2 (e+1)) :
    Nat.clog 2 w≤e+Nat.clog 2 C+Nat.clog 2 (Nat.clog 2 (Nat.clog 2 w+1)) := by
  by_cases big:Nat.clog 2 w≤e
  · omega
  let b := Nat.clog 2 (Nat.clog 2 w+1)
  have sm : Nat.clog 2 (e+1)≤b := Nat.clog_mono_right _ (by omega)
  have pC := Nat.le_pow_clog (by decide : 1<2) C
  have pb := Nat.le_pow_clog (by decide : 1<2) b
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  rw [pow_add,pow_add,mul_comm (2^e)]
  exact bound.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ pC) (sm.trans pb))

theorem constant_budget (w e:ℕ) (ep:0<e) {g Q:ℝ} (gap:0<g)
    (low:g/survival e^(w/Nat.clog 2 (e+1))≤Q) (C:ℕ) (large:1+2*Real.log (Q/g)≤C) :
    Nat.clog 2 w≤e+Nat.clog 2 C+Nat.clog 2 (Nat.clog 2 (Nat.clog 2 w+1)) := by
  have raw := width_budget w e ep gap low
  have pow1 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
  have right : (2:ℝ)^(e+1)*Real.log (Q/g)+1≤(C:ℝ)*2^e := by
    rw [pow_succ]
    nlinarith only [pow1,mul_le_mul_of_nonneg_right large (show (0:ℝ)≤2^e by positivity)]
  have whole := raw.le.trans (mul_le_mul_of_nonneg_right right (Nat.cast_nonneg _))
  exact triple_log w e C (by exact_mod_cast whole)

end Paper7.NormalBarrier.FieldProbe

#print axioms Paper7.NormalBarrier.FieldProbe.constant_budget
