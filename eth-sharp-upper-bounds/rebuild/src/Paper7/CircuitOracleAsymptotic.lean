import Paper7.CircuitOracleThreshold
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Original asymptotic quantifiers, with a real base-two logarithm.
The finite counting threshold applies to every machine at a common
sufficiently large length. -/

namespace Paper7.CircuitLanguages.Hidden
open Filter Asymptotics
open scoped Topology

theorem rounded_budget (w T : ℕ) (positive : 0<T) (bound : Real.logb 2 T≤(w:ℝ)/4) :
    T≤2^(w/4+1) := by
  have realBound := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (show 0<(T:ℝ) by exact_mod_cast positive)).mp bound
  have step : w≤4*(w/4+1) := by omega
  have step' : (w:ℝ)≤4*((w/4+1:ℕ):ℝ) := by exact_mod_cast step
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show (w:ℝ)/4≤((w/4+1:ℕ):ℝ) by linarith)
  rw [Real.rpow_natCast] at h
  exact_mod_cast realBound.trans h

theorem thresholds (N w B T : ℕ→ℕ) (wide : Tendsto w atTop atTop)
    (rowScale : (fun n => (w n:ℝ)) =o[atTop] (fun n => (N n:ℝ)))
    (adviceScale : (fun n => (B n:ℝ)) =o[atTop] (fun n => (N n:ℝ)))
    (probe : ∀ᶠ n in atTop,0<T n ∧ Real.logb 2 (T n)≤(w n:ℝ)/4) :
    ∀ᶠ n in atTop,128≤w n ∧ 16*w n≤N n ∧ 128*B n≤N n ∧ 1≤T n ∧ T n≤2^(w n/4+1) := by
  filter_upwards [tendsto_atTop.1 wide 128,rowScale.bound (show (0:ℝ)<1/16 by norm_num),
    adviceScale.bound (show (0:ℝ)<1/128 by norm_num),probe] with n hw hn hb ht
  simp only [Real.norm_eq_abs,Nat.abs_cast] at hn hb
  refine ⟨hw,?_,?_,ht.1,rounded_budget _ _ ht.1 ht.2⟩
  · exact_mod_cast (show 16*(w n:ℝ)≤N n by linarith)
  · exact_mod_cast (show 128*(B n:ℝ)≤N n by linarith)

theorem eventual_failure (w B T : ℕ→ℕ) (wide : Tendsto w atTop atTop)
    (rowScale : (fun n => (w n:ℝ)) =o[atTop] (fun n => ((2^n:ℕ):ℝ)))
    (adviceScale : (fun n => (B n:ℝ)) =o[atTop] (fun n => ((2^n:ℕ):ℝ)))
    (probe : ∀ᶠ n in atTop,0<T n ∧ Real.logb 2 (T n)≤(w n:ℝ)/4) :
    ∀ᶠ n in atTop,∀(S : Type) (E : Experiment S (2^n) (2^(w n)) (B n)),
      ∃u,∀b,E.run.output (E.run.raw (E.start b) (mark u) (2^n*T n))≠u.1 := by
  filter_upwards [thresholds (2^·) w B T wide rowScale adviceScale probe] with n h
  intro S E
  exact failing_table E h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end Paper7.CircuitLanguages.Hidden
#print axioms Paper7.CircuitLanguages.Hidden.eventual_failure
