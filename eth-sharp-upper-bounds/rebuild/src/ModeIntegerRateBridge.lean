import ModeIntegerGrouping
import ModeVisitExactGrouping

set_option autoImplicit false
namespace SharpETH.ModeBudget

theorem quarterGroups_eq_ceil_root (n : Nat) :
    quarterGroups n = Nat.ceil (Real.sqrt (Real.sqrt (n : ℝ))) := by
  have q (j : Nat) :
      Nat.ceil (Real.sqrt (Real.sqrt (n : ℝ))) ≤ j ↔ n ≤ j^4 := by
    rw [Nat.ceil_le, Real.sqrt_le_left (Nat.cast_nonneg j),
      Real.sqrt_le_left (sq_nonneg (j : ℝ))]
    norm_num only [← pow_mul, Nat.reduceMul]
    exact_mod_cast (Iff.rfl : n ≤ j^4 ↔ n ≤ j^4)
  exact Nat.le_antisymm ((quarterGroups_least n _).2 ((q _).1 le_rfl))
    ((q _).2 ((quarterGroups_least n _).1 le_rfl))

theorem quarterGroups_pair_bound (n : Nat) (hn : 0 < n) :
    ((quarterGroups n : ℝ) * (quarterGroups n : ℝ)) ≤ 4 * Real.sqrt (n : ℝ) := by
  rw [quarterGroups_eq_ceil_root]
  exact quarter_group_square n (by exact_mod_cast hn)

#print axioms quarterGroups_eq_ceil_root
#print axioms quarterGroups_pair_bound
end SharpETH.ModeBudget

