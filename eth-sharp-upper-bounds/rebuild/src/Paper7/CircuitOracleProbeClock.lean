import Paper7.CircuitOracleProbeTrace

/-! One rational constant 1/32 works for all claimed witness powers.
The larger stage clock has at most ceil(m^alpha/16) exponent bits.
The exact geometric bound is strictly below the 2^m candidate keys. -/

namespace Paper7.CircuitLanguages.Relativized.Probes.Exponent
open Hidden
variable (a : Exponent)

def stageExp (m : ℕ) := (a.ticks m+15)/16
def stageTime (m : ℕ) := 2^(a.stageExp m)

theorem beta_ge : 1≤a.beta := by
  unfold beta
  apply (one_le_div (by exact_mod_cast a.positive : (0:ℝ)<a.numerator)).mpr
  exact_mod_cast a.proper.le

theorem stage_round (m : ℕ) :
    (m:ℝ)^a.alpha/16≤a.stageExp m ∧ (a.stageExp m:ℝ)≤((m:ℝ)^a.alpha+16)/16 := by
  let d := a.ticks m
  have lo : d≤16*a.stageExp m := by unfold stageExp; dsimp [d]; omega
  have hi : 16*a.stageExp m≤d+15 := by unfold stageExp; dsimp [d]; omega
  have r : (m:ℝ)^a.alpha≤d := by dsimp [d]; rw [rounded]; exact Nat.le_ceil _
  have r' : (d:ℝ)<(m:ℝ)^a.alpha+1 := by
    dsimp [d]; rw [rounded]; exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have l : (d:ℝ)≤16*(a.stageExp m:ℝ) := by exact_mod_cast lo
  have h : 16*(a.stageExp m:ℝ)≤(d:ℝ)+15 := by exact_mod_cast hi
  constructor <;> linarith

theorem log_clock (m : ℕ) : logSize (a.stageTime m)=(a.stageExp m:ℝ) := by
  unfold logSize stageTime
  rw [max_eq_left Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow]
  norm_num

theorem strict (m : ℕ) (positive : 1≤m) (large : 16≤(m:ℝ)^a.alpha) :
    (a.stageTime m:ℝ)*(2:ℝ)^potential a.beta (logSize (a.stageTime m))<(2:ℝ)^m := by
  let t : ℝ := a.stageExp m
  let v : ℝ := (m:ℝ)^a.alpha
  have t0 : 0≤t := Nat.cast_nonneg _
  have v0 : 0≤v := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have m1 : (1:ℝ)≤m := by exact_mod_cast positive
  have m0 : (0:ℝ)<m := by linarith
  have tbound : t≤v/8 := by
    have b := (a.stage_round m).2
    change t≤(v+16)/16 at b
    change 16≤v at large
    linarith
  have power := Real.rpow_le_rpow t0 tbound a.signs.2.2.le
  have comp : v^a.beta=(m:ℝ) := by simp only [v,←Real.rpow_mul (Nat.cast_nonneg _),a.product,Real.rpow_one]
  rw [Real.div_rpow v0 (by norm_num),comp] at power
  have eight := Real.self_le_rpow_of_one_le (by norm_num : (1:ℝ)≤8) a.beta_ge
  have price : t^a.beta≤(m:ℝ)/8 := power.trans (div_le_div_of_nonneg_left m0.le (by norm_num) eight)
  have p2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg a.beta_ge)
  rw [Real.rpow_neg_one] at p2
  have den : (1/2:ℝ)≤1-(2:ℝ)^(-a.beta) := by linarith
  have rate := div_le_div_of_nonneg_left (Real.rpow_nonneg t0 a.beta) (by norm_num : (0:ℝ)<1/2) den
  have small := Real.rpow_le_self_of_one_le m1 a.signs.2.1.le
  change v≤(m:ℝ) at small
  have total : t+potential a.beta t<(m:ℝ) := by
    unfold potential
    linarith
  rw [a.log_clock]
  change ((2^(a.stageExp m):ℕ):ℝ)*(2:ℝ)^potential a.beta t<(2:ℝ)^m
  push_cast
  rw [←Real.rpow_natCast (2:ℝ) (a.stageExp m),←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_natCast (2:ℝ) m]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) total

theorem few (M : Machine q k) (x : ReductionLanguages.Input) (base : Raw→Bool) (m : ℕ) (positive : 1≤m)
    (large : 16≤(m:ℝ)^a.alpha) :
    (trace base (execution (CircuitScheme.scheme a.ticks) M x (a.stageTime m))).length<2^m := by
  rw [trace_length]
  have depth := Depth.reads (execution (CircuitScheme.scheme a.ticks) M x (a.stageTime m)) base
  have bound := (execution_bound a M x (a.stageTime m)).trans_lt (a.strict m positive large)
  exact depth.trans_lt (by exact_mod_cast bound)

end Paper7.CircuitLanguages.Relativized.Probes.Exponent
#print axioms Paper7.CircuitLanguages.Relativized.Probes.Exponent.strict
#print axioms Paper7.CircuitLanguages.Relativized.Probes.Exponent.few
