import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! One bounded-width accumulator and binary depth-first traversal.
The production function never constructs a list of assignments or counts. -/
namespace SharpETH.HighLaunch
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

def walk (w : ℕ) : (k : ℕ) → ((Fin k → Bool) → ℕ) → BitVec w → BitVec w
  | 0, f, acc => acc + BitVec.ofNat w (f Fin.elim0)
  | k+1, f, acc =>
    let z := walk w k (fun g => f (Fin.cons false g)) acc
    walk w k (fun g => f (Fin.cons true g)) z

private theorem split_sum (k : ℕ) (f : (Fin (k+1) → Bool) → ℕ) :
    (∑ x : Fin (k+1) → Bool, f x) =
      (∑ g : Fin k → Bool, f (Fin.cons false g)) +
      (∑ g : Fin k → Bool, f (Fin.cons true g)) := by
  let e := (Fin.consEquiv (fun _ : Fin (k+1) => Bool))
  calc
    _ = ∑ q : Bool × (Fin k → Bool), f (e q) := by
      apply Fintype.sum_equiv e.symm
      intro g
      simp
    _ = _ := by rw [Fintype.sum_prod_type]; simp [e,Fin.consEquiv,add_comm]

theorem walk_mod (w k : ℕ) (f : (Fin k → Bool) → ℕ) (acc : BitVec w) :
    (walk w k f acc).toNat = (acc.toNat + ∑ a : Fin k → Bool, f a) % 2^w := by
  induction k generalizing acc with
  | zero =>
    have eq : (∑ a : Fin 0 → Bool, f a) = f Fin.elim0 := by
      apply Finset.sum_eq_single_of_mem (Fin.elim0 : Fin 0 → Bool) (Finset.mem_univ _)
      · intro b _ ne
        exact (ne (Subsingleton.elim ..)).elim
    rw [walk, eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  | succ k ih =>
    rw [walk, ih, ih, Nat.mod_add_mod, split_sum, Nat.add_assoc]

theorem start_exact (n k : ℕ) (f : (Fin k → Bool) → ℕ)
    (h : (∑ a : Fin k → Bool, f a) ≤ 2^n) :
    (walk (n+1) k f 0).toNat = ∑ a : Fin k → Bool, f a := by
  rw [walk_mod]
  change ((BitVec.ofNat (n+1) 0).toNat + _) % _ = _
  rw [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt]
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))

#print axioms walk_mod
#print axioms start_exact
end SharpETH.HighLaunch
