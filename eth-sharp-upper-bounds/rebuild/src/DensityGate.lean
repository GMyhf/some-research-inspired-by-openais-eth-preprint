import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace SharpETH

/-- Exact integer threshold for choosing the sparse branch. No real logarithm
or per-input choice of constants is part of the executable predicate. -/
def densityBudget (n : ℕ) : ℕ := Nat.log 2 (2 + Nat.log 2 (2+n))

def chooseSparse (n m : ℕ) : Bool := decide (m ≤ n * densityBudget n)

theorem chooseSparse_iff (n m : ℕ) :
    chooseSparse n m = true ↔ m ≤ n * densityBudget n := by
  simp [chooseSparse]

theorem chooseSparse_until (D n m : ℕ) (hn : 2^(2^D) ≤ n)
    (hD : m ≤ D*n) : chooseSparse n m = true := by
  rw [chooseSparse_iff]
  have h₁ : 2^D ≤ Nat.log 2 (2+n) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  have h₂ : D ≤ densityBudget n :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  calc
    m ≤ D*n := hD
    _ = n*D := Nat.mul_comm ..
    _ ≤ n*densityBudget n := Nat.mul_le_mul_left n h₂

theorem budget_positive (n : ℕ) : 1 ≤ densityBudget n := by
  apply Nat.le_log_of_pow_le (by decide)
  simp [pow_one]

theorem chooseDense_iff (n m : ℕ) :
    chooseSparse n m = false ↔ n * densityBudget n < m := by
  simp [chooseSparse]

/-- A finite exception interval for each fixed density. This statement
does not yet implement or charge the physical machine branch. -/
theorem dense_fixed_density_exception (D n m : ℕ) (hD : m ≤ D*n)
    (hchoose : chooseSparse n m = false) : n < 2^(2^D) := by
  by_contra! hn
  rw [chooseSparse_until D n m hn hD] at hchoose
  cases hchoose

#print axioms chooseSparse_iff
#print axioms chooseSparse_until
#print axioms budget_positive
#print axioms chooseDense_iff
#print axioms dense_fixed_density_exception
end SharpETH

