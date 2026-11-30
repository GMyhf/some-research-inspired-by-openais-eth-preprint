import Paper7.AlgebraPermissionBitPrice
import Mathlib.Data.Nat.Choose.Bounds

/-! Rounding-explicit growth laws for a shared multiplication depth and
one exposed digit. The finite implications also cover constant-weight
decision, with its exact logarithmic loss. -/

namespace Paper7.PermissionGrowth

open Finset PermissionBitPrice
open scoped BigOperators

theorem capacity_bound (B D : ℕ) : capacity B D ≤ (B+1)^D := by
  let total (d : ℕ) := ∑ j ∈ range (d+1), B.choose j
  have step (d : ℕ) : B.choose (d+1) ≤ total d * B := by
    have advance : B.choose (d+1) ≤ B.choose d * B := calc
      _ ≤ B.choose (d+1) * (d+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ = B.choose d * (B-d) := Nat.choose_succ_right_eq B d
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    have appears : B.choose d ≤ total d :=
      single_le_sum (fun i _ => Nat.zero_le (B.choose i)) (mem_range.mpr (Nat.lt_succ_self d))
    exact advance.trans (Nat.mul_le_mul_right B appears)
  have bound (d : ℕ) : total d ≤ (B+1)^d := by
    induction d with
    | zero => simp [total]
    | succ d ih =>
      have eq : total (d+1) = total d + B.choose (d+1) := sum_range_succ _ _
      rw [eq, pow_succ]
      exact (Nat.add_le_add_left (step d) _).trans
        ((by ring : total d + total d * B = total d * (B+1)).le.trans (Nat.mul_le_mul_right _ ih))
  have incl : range (min B D + 1) ⊆ range (D+1) := range_subset_range.mpr (by omega)
  exact (sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => Nat.zero_le (B.choose i))).trans (bound D)

theorem polynomial_log {k t d : ℕ} (small : d ≤ k) :
    (t+d).choose d ≤ 2 ^ (d * Nat.clog 2 (t+k+1)) := calc
  _ ≤ (t+d)^d := Nat.choose_le_pow _ _
  _ ≤ (2^Nat.clog 2 (t+k+1))^d :=
    Nat.pow_le_pow_left ((by omega : t+d ≤ t+k+1).trans (Nat.le_pow_clog (by decide) _)) _
  _ = _ := by rw [← pow_mul, Nat.mul_comm]

theorem depth_price {k t h : ℕ} (small : 2^h ≤ k)
    (whole : 2^k ≤ (t+2^h).choose (2^h)) : k ≤ 2^h * Nat.clog 2 (t+k+1) :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (whole.trans (polynomial_log small))

theorem depth_promise {k t h : ℕ} (small : 2^h ≤ k)
    (promise : k.choose (k/2) ≤ (t+2^h).choose (2^h)) :
    k ≤ Nat.clog 2 (k+1) + 2^h * Nat.clog 2 (t+k+1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  exact (DecisionMinor.middle k).trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (promise.trans (polynomial_log small)))

theorem bit_price {k t d : ℕ} (promise : k.choose (k/2) ≤ capacity (terms t d) (2^d)) :
    2^k ≤ (k+1) * (terms t d + 1)^(2^d) :=
  (DecisionMinor.middle k).trans (Nat.mul_le_mul_left _ (promise.trans (capacity_bound _ _)))

theorem exponential {k t d s : ℕ} (enough : Nat.clog 2 (k+1) + s * 2^d ≤ k)
    (promise : k.choose (k/2) ≤ capacity (terms t d) (2^d)) : 2^s ≤ terms t d + 1 := by
  have h : 2 ^ Nat.clog 2 (k+1) * (2^s)^(2^d) ≤
      2 ^ Nat.clog 2 (k+1) * (terms t d + 1)^(2^d) := calc
    _ = 2 ^ (Nat.clog 2 (k+1) + s * 2^d) := by rw [← pow_mul, pow_add]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) enough
    _ ≤ _ := (bit_price promise).trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))
  exact (Nat.pow_le_pow_iff_left (Nat.two_pow_pos _).ne').mp (Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _))

#print axioms capacity_bound
#print axioms depth_price
#print axioms depth_promise
#print axioms exponential

end Paper7.PermissionGrowth
