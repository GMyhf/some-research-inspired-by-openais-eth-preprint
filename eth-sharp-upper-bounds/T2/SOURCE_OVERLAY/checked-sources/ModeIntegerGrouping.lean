import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

set_option autoImplicit false
namespace SharpETH.ModeBudget

/-- Two integer square roots, at one below the input, give the exact
    ceiling fourth root without real arithmetic. -/
def quarterGroups (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.sqrt (Nat.sqrt (n - 1)) + 1

theorem quarterGroups_least (n J : Nat) :
    quarterGroups n ≤ J ↔ n ≤ J^4 := by
  by_cases hz : n = 0
  · simp [hz, quarterGroups]
  have hp : 0 < n := Nat.pos_of_ne_zero hz
  have hpower (j : Nat) : (j^2)^2 = j^4 := by ring
  simp only [quarterGroups, if_neg hz]
  rw [Nat.succ_le_iff, Nat.sqrt_lt', Nat.sqrt_lt', hpower]
  omega

theorem quarterGroups_nonzero (n : Nat) (hn : 0 < n) : 0 < quarterGroups n := by
  by_contra! hc
  have h := (quarterGroups_least n 0).mp hc
  simp at h
  omega

theorem quarterGroups_pow (n : Nat) : n ≤ quarterGroups n ^ 4 :=
  (quarterGroups_least n _).mp (Nat.le_refl _)

theorem quarterGroups_prev_pow (n : Nat) (hn : 0 < n) :
    (quarterGroups n - 1)^4 < n := by
  apply Nat.lt_of_not_ge
  intro h
  have hh := (quarterGroups_least n _).mpr h
  have := quarterGroups_nonzero n hn
  omega

#print axioms quarterGroups_least
#print axioms quarterGroups_nonzero
#print axioms quarterGroups_pow
#print axioms quarterGroups_prev_pow
end SharpETH.ModeBudget

