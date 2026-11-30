import Paper7.CircuitOracleCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-! Uniform power bound for the number of short positive logs. -/

namespace Paper7.CircuitLanguages.Hidden
open scoped BigOperators

theorem partial_binomial (Q j H : ℕ) (hj : j≤Q) (hH : 1≤H) (cap : Q≤H*j) :
    (∑i∈Finset.range (j+1),Q.choose i)≤(4*H)^j := by
  have Hpos : 0<(H:ℝ) := by exact_mod_cast hH
  let x : ℝ := (H:ℝ)⁻¹
  have xp : 0<x := inv_pos.mpr Hpos
  have x1 : x≤1 := by
    apply (inv_le_one₀ Hpos).mpr
    exact_mod_cast hH
  have first : (∑i∈Finset.range (j+1),(Q.choose i:ℝ))*x^j≤(x+1)^Q := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑i∈Finset.range (j+1),x^i*(Q.choose i:ℝ) := by
        apply Finset.sum_le_sum
        intro i hit
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one xp.le x1 (Nat.le_of_lt_succ (Finset.mem_range.mp hit))) (by positivity)
      _ ≤ ∑i∈Finset.range (Q+1),x^i*(Q.choose i:ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intros
        positivity
      _ = _ := by simp [add_pow]
  have cap' : (Q:ℝ)≤(H:ℝ)*j := by exact_mod_cast cap
  have xQ : (Q:ℝ)*x≤j := by
    change (Q:ℝ)*(H:ℝ)⁻¹≤j
    rw [←div_eq_mul_inv,div_le_iff₀ Hpos]
    linarith
  have exp4 : Real.exp 1≤4 := by linarith [Real.exp_one_lt_d9]
  have bound : (x+1)^Q≤(4:ℝ)^j := calc
    _ ≤ (Real.exp x)^Q := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) Q
    _ = Real.exp ((Q:ℝ)*x) := (Real.exp_nat_mul x Q).symm
    _ ≤ Real.exp (j:ℝ) := Real.exp_le_exp.mpr xQ
    _ = (Real.exp 1)^j := by simpa using Real.exp_nat_mul 1 j
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp4 _
  have both := mul_le_mul_of_nonneg_right (first.trans bound) (show (0:ℝ)≤(H:ℝ)^j by positivity)
  rw [mul_assoc,←mul_pow,show x*(H:ℝ)=1 from inv_mul_cancel₀ Hpos.ne',one_pow,mul_one,←mul_pow] at both
  exact_mod_cast both

theorem binomial_bounds (Q j H : ℕ) (hj : j≤Q) (hH : 1≤H) (cap : Q≤H*j) :
    (∑i∈Finset.range j,Q.choose i)≤(4*H)^j ∧ Q.choose j≤(4*H)^j := by
  have upper := partial_binomial Q j H hj hH cap
  rw [Finset.sum_range_succ] at upper
  omega

end Paper7.CircuitLanguages.Hidden
#print axioms Paper7.CircuitLanguages.Hidden.partial_binomial
