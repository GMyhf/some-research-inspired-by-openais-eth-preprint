import Paper7.MainLayoutIntegers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A direct row-sum norm estimate for the cleared integer matrix. The
bound counts every exchange and every falling-factor term, independently
of the auxiliary array size. -/

namespace Paper7.MainLayout
open scoped BigOperators

variable {T A:Type} [Fintype T] [DecidableEq T] [LinearOrder A] [Fintype A]

def rowNorm (m:Label T A→Label T A→ℤ) (u:Label T A) : ℤ := ∑y,|m u y|

omit [LinearOrder A] in
theorem increment_norm (a:ℕ) (m:Label T A→Label T A→ℤ) (B:ℤ) (bound:∀u,rowNorm m u≤B) (u:Label T A) :
    rowNorm (increment a m) u≤(2*Fintype.card T+2*a)*B := by
  have pair (t:T) : (∑y,|m u y-m (exchange t u) y|)≤B+B := by
    calc
      _ ≤ ∑y,(|m u y|+|m (exchange t u) y|) := Finset.sum_le_sum (fun y _ => abs_sub ..)
      _ = rowNorm m u+rowNorm m (exchange t u) := Finset.sum_add_distrib
      _ ≤ _ := add_le_add (bound u) (bound _)
  calc
    _ ≤ ∑y,((∑t,|m u y-m (exchange t u) y|)+2*a*|m u y|) := by
      apply Finset.sum_le_sum
      intro y _
      unfold increment
      exact (abs_sub ..).trans (add_le_add (Finset.abs_sum_le_sum_abs ..) (by simp [abs_mul]))
    _ = (∑t,∑y,|m u y-m (exchange t u) y|)+2*a*rowNorm m u := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun y t => |m u y-m (exchange t u) y|),←Finset.mul_sum]
      rfl
    _ ≤ (∑_t:T,(B+B))+2*a*B := add_le_add (Finset.sum_le_sum (fun t _ => pair t))
      (mul_le_mul_of_nonneg_left (bound _) (by positivity))
    _ = _ := by simp; ring

theorem chain_norm (lo j:ℕ) (extent:lo+j≤Fintype.card T) (u:Label T A) :
    rowNorm (chain lo j) u≤(4*(Fintype.card T:ℤ))^j := by
  induction j generalizing u with
  | zero => simp [rowNorm,chain,abs_ite]
  | succ j ih =>
    have prev : lo+j≤Fintype.card T := by omega
    have step := increment_norm (lo+j) (chain lo j) _ (ih prev) u
    have a : (lo:ℤ)+j≤Fintype.card T := by exact_mod_cast prev
    have q : 0≤(4*(Fintype.card T:ℤ))^j := by positivity
    change rowNorm (increment (lo+j) (chain lo j)) u≤_
    rw [pow_succ']
    apply step.trans
    apply mul_le_mul_of_nonneg_right _ q
    push_cast
    linarith

theorem intMatrix_norm [Nonempty T] (lo k:ℕ) (extent:lo+k≤Fintype.card T) (u:Label T A) :
    rowNorm (intMatrix lo k) u≤(k+1:ℕ)*(k.factorial:ℤ)*(4*(Fintype.card T:ℤ))^k := by
  let B := (4*(Fintype.card T:ℤ))^k
  have upper (j:ℕ) (hj:j∈Finset.range (k+1)) :
      ((k.factorial/j.factorial:ℕ):ℤ)*rowNorm (chain lo j) (full u)≤k.factorial*B := by
    have le : j≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have p0 : (1:ℤ)≤4*(Fintype.card T:ℤ) := by
      have h : (0:ℤ)<Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
      linarith
    have sub := chain_norm lo j (by omega : lo+j≤Fintype.card T) (full u)
    have small : rowNorm (chain lo j) (full u)≤B := sub.trans (pow_le_pow_right₀ p0 le)
    have ratio : ((k.factorial/j.factorial:ℕ):ℤ)≤k.factorial := by exact_mod_cast Nat.div_le_self k.factorial j.factorial
    exact (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ratio (by dsimp [B]; positivity))
  calc
    _ ≤ ∑y,∑j∈Finset.range (k+1),((k.factorial/j.factorial:ℕ):ℤ)*|chain lo j (full u) y| := by
      apply Finset.sum_le_sum
      intro y _
      simp only [intMatrix,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      apply (Finset.abs_sum_le_sum_abs ..).trans_eq
      apply Finset.sum_congr rfl
      intro j _
      have nonnegative : (0:ℤ)≤((k.factorial/j.factorial:ℕ):ℤ) := Nat.cast_nonneg _
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nonnegative]
    _ = ∑j∈Finset.range (k+1),((k.factorial/j.factorial:ℕ):ℤ)*rowNorm (chain lo j) (full u) := by
      rw [Finset.sum_comm]
      simp [rowNorm,Finset.mul_sum]
    _ ≤ ∑_j∈Finset.range (k+1),(k.factorial:ℤ)*B := Finset.sum_le_sum upper
    _ = _ := by simp [B,mul_assoc]

end Paper7.MainLayout

#print axioms Paper7.MainLayout.intMatrix_norm
