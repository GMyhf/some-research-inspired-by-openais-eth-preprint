import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

namespace ETHSharp.ChooseEntropy

/-- The binomial single-term bound at the auxiliary evaluation point 1/B.
No asymptotic inequality or factorial approximation is assumed. -/
theorem choose_le_exp_mul_pow (n k : ℕ) (B : ℝ) (hB : 0 < B)
    (h : (n : ℝ) ≤ B * k) : (n.choose k : ℝ) ≤ (Real.exp 1 * B) ^ k := by
  by_cases hk : k ≤ n
  · have hterms : (n.choose k : ℝ) * (1 / B) ^ k ≤ ((1 / B) + 1) ^ n := by
      rw [add_pow]
      have hm : k ∈ Finset.range (n+1) := by simpa using Nat.lt_succ_of_le hk
      have hx := Finset.single_le_sum (f := fun m => (1 / B) ^ m * (1 : ℝ) ^ (n - m) * (n.choose m : ℝ))
        (fun i _ => by positivity) hm
      simpa [mul_comm] using hx
    have hp : ((1 / B) + 1) ^ n ≤ Real.exp (k : ℝ) := calc
      _ ≤ (Real.exp (1 / B)) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        exact Real.add_one_le_exp _
      _ = Real.exp ((n : ℝ) * (1 / B)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_iff₀ hB]
        simpa [mul_comm] using h
    have hmul := mul_le_mul_of_nonneg_right (hterms.trans hp) (show 0 ≤ B ^ k by positivity)
    have hc : (1 / B) ^ k * B ^ k = (1 : ℝ) := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ hB.ne', one_pow]
    rw [mul_assoc, hc, mul_one] at hmul
    simpa [mul_pow, ← Real.exp_nat_mul] using hmul
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero]
    positivity

/-- Explicit logarithmic wire-cost corollary, for nonzero binomial count. -/
theorem logb_choose_le (n k : ℕ) (B : ℝ) (hB : 0 < B) (hk : k ≤ n)
    (h : (n : ℝ) ≤ B * k) :
    Real.logb 2 (n.choose k : ℝ) ≤ (k : ℝ) * (1 + Real.log B) / Real.log 2 := by
  have hx : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hh := Real.log_le_log hx (choose_le_exp_mul_pow n k B hB h)
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp] at hh
  unfold Real.logb
  exact div_le_div_of_nonneg_right hh (by positivity)

/-- A uniform cap on selected weight suffices: pad the combinatorial
upper-bound parameter, without changing the input or assuming a lower bound
on the actual sparsity. -/
theorem logb_starsBars_le (n k cap : ℕ) (B : ℝ)
    (hcap : k ≤ cap) (hB : 0 < B) (h : ((n + cap : ℕ) : ℝ) ≤ B * cap) :
    Real.logb 2 ((n + k).choose k : ℝ) ≤
      (cap : ℝ) * (1 + Real.log B) / Real.log 2 := by
  have hm : (n+k).choose k ≤ (n+cap).choose cap := by
    calc
      _ = (n+k).choose n := (Nat.choose_symm_add (a := n) (b := k)).symm
      _ ≤ (n+cap).choose n := Nat.choose_le_choose _ (Nat.add_le_add_left hcap _)
      _ = _ := Nat.choose_symm_add
  have hp : 0 < ((n+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left k n)
  exact (Real.logb_le_logb_of_le (by norm_num) hp (by exact_mod_cast hm)).trans
    (logb_choose_le (n+cap) cap B hB (Nat.le_add_left cap n) h)

end ETHSharp.ChooseEntropy

#print axioms ETHSharp.ChooseEntropy.choose_le_exp_mul_pow
#print axioms ETHSharp.ChooseEntropy.logb_choose_le
#print axioms ETHSharp.ChooseEntropy.logb_starsBars_le

