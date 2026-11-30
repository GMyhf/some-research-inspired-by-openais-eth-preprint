import T2ModeMachineGrouping
import ModeVisitExactGrouping

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.T2ModeMachine
open Filter
open scoped Topology

private theorem sqrt2_pow_four (n : Nat) :
    (Real.sqrt (Real.sqrt (n : ℝ)))^4 = (n : ℝ) := by
  rw [show (4 : Nat) = 2*2 by decide, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ)), Real.sq_sqrt (Nat.cast_nonneg n)]

theorem groups_eq_manuscript (n : Nat) :
    groups n = Nat.ceil (Real.sqrt (Real.sqrt (n : ℝ))) := by
  let r := Real.sqrt (Real.sqrt (n : ℝ))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r^4 = (n : ℝ) := sqrt2_pow_four n
  have hpow (j : Nat) : n ≤ j^4 ↔ r ≤ (j : ℝ) := by
    constructor
    · intro h
      by_contra! e
      have hlt := pow_lt_pow_left₀ e (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (by decide : (4 : Nat) ≠ 0)
      have hle : (n : ℝ) ≤ (j : ℝ)^4 := by exact_mod_cast h
      rw [hr] at hlt
      exact (not_lt_of_ge hle) hlt
    · intro h
      have p : r^4 ≤ (j : ℝ)^4 := pow_le_pow_left₀ hr0 h 4
      rw [hr] at p
      exact_mod_cast p
  apply Nat.le_antisymm
  · exact Nat.find_min' _ ((hpow _).mpr (Nat.le_ceil r))
  · exact Nat.ceil_le.mpr ((hpow _).mp (groups_spec n))

theorem group_square (n : Nat) (h : 1 ≤ n) :
    ((groups n : ℝ)*(groups n : ℝ)) ≤ 4*Real.sqrt (n : ℝ) := by
  rw [groups_eq_manuscript]
  exact SharpETH.ModeBudget.quarter_group_square (n : ℝ) (by exact_mod_cast h)

#print axioms groups_eq_manuscript
#print axioms group_square
end SharpETH.Compact.T2ModeMachine

