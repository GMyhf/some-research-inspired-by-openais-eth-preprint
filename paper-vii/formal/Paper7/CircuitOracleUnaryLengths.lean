import Paper7.CircuitOracleUnaryStage
import Mathlib.Data.Nat.Find

/-! An effective length search at each stage. Only integer clocks,
addresses, and root values occur in the search predicate. Eventual
polynomial domination supplies termination for every positive k. -/

namespace Paper7.CircuitLanguages.Relativized.UnaryStage
open Filter Probes

theorem polynomial (a : Exponent) (K : ℕ) : ∀ᶠm : ℕ in atTop,(m+1)^K≤a.stageTime m := by
  let c : ℝ := Real.log 2/(16*((K:ℝ)+1))
  have cp : 0<c := by dsimp [c]; positivity
  filter_upwards [(ReductionLanguages.log_length_power a.alpha a.signs.1).bound cp] with m save
  have nn : (0:ℝ)≤m := Nat.cast_nonneg _
  have p : 0≤Real.log ((m:ℝ)+1) := Real.log_nonneg (by linarith)
  have rate := Real.rpow_nonneg nn a.alpha
  simp only [Real.norm_eq_abs,abs_of_nonneg p,abs_of_nonneg rate] at save
  have denom : (0:ℝ)<16*((K:ℝ)+1) := by positivity
  have scaled : Real.log ((m:ℝ)+1)*(16*((K:ℝ)+1))≤Real.log 2*(m:ℝ)^a.alpha := by
    apply (le_div_iff₀ denom).mp
    simpa only [c,div_mul_eq_mul_div] using save
  have stage := (a.stage_round m).1
  have fact := mul_le_mul_of_nonneg_right stage (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have exponent : (K:ℝ)*Real.log ((m:ℝ)+1)≤(a.stageExp m:ℝ)*Real.log 2 := by nlinarith only [scaled,p,fact]
  have reversed := Real.exp_le_exp.mpr exponent
  rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by linarith : (0:ℝ)<m+1),Real.exp_log (by norm_num : (0:ℝ)<2)] at reversed
  exact_mod_cast reversed

def eligible (a : Exponent) (prior k n : ℕ) := prior<n ∧ 1≤n ∧ 17≤a.ticks (n^k) ∧
  2*(row k n).length+2+n^k≤a.stageTime (n^k)

instance (a : Exponent) (p k n : ℕ) : Decidable (eligible a p k n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem exists_length (a : Exponent) (prior k : ℕ) (pos : 0<k) : ∃n,eligible a prior k n := by
  have growth := (tendsto_rpow_atTop a.signs.1).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨m₀,all⟩ := eventually_atTop.1 ((polynomial a 2).and (growth.eventually_ge_atTop 17))
  let n := m₀+prior+(Fields.natField k).length+10
  have np : 1≤n := by dsimp [n]; omega
  have nm : n≤n^k := by simpa only [pow_one] using Nat.pow_le_pow_right np pos
  have near : m₀≤n^k := (show m₀≤n by dsimp [n]; omega).trans nm
  have ⟨fee,ex⟩ := all (n^k) near
  change (17:ℝ)≤((n^k:ℕ):ℝ)^a.alpha at ex
  have rnd : 17≤a.ticks (n^k) := by
    rw [a.rounded]
    exact_mod_cast ex.trans (Nat.le_ceil _)
  refine ⟨n,by dsimp [n]; omega,np,rnd,?_⟩
  apply Nat.le_trans _ fee
  simp only [row,List.length_append,List.length_replicate]
  have c : (Fields.natField k).length+10≤n := by dsimp [n]; omega
  have m : 10≤n^k := by omega
  have sq := Nat.mul_le_mul_left (n^k) m
  nlinarith only [sq,nm,c,m]

def length (a : Exponent) (prior k : ℕ) (positive : 0<k) := Nat.find (exists_length a prior k positive)

theorem chosen (a : Exponent) (prior k : ℕ) (positive : 0<k) : eligible a prior k (length a prior k positive) :=
  Nat.find_spec (exists_length a prior k positive)

theorem large_power (a : Exponent) (m : ℕ) (size : 17≤a.ticks m) : 16≤(m:ℝ)^a.alpha := by
  rw [a.rounded] at size
  have high : (16:ℝ)<(m:ℝ)^a.alpha := (Nat.lt_ceil).mp (show 16<⌈(m:ℝ)^a.alpha⌉₊ by omega)
  exact high.le

end Paper7.CircuitLanguages.Relativized.UnaryStage
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.chosen
