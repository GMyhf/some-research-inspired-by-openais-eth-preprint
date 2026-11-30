import Paper7.NewtonDenseAddressArithmetic
import Mathlib.Data.Nat.Choose.Factorization

/-! The address width is derived from the original binary side lengths.
Factorial values are never stored: their binary exponents and odd residues
fit the index and working fields. -/

namespace Paper7.DenseNewton.AddressArithmetic

open Paper7.FinitePrecision
open scoped BigOperators

def largest (n : Fin r → ℕ) := max 2 (Finset.univ.sup n)
def width (K : ℕ) (n : Fin r → ℕ) := K+r*(largest n).size+2

theorem side_le (n : Fin r → ℕ) (i : Fin r) : n i≤largest n :=
  (Finset.le_sup (f:=n) (Finset.mem_univ i)).trans (le_max_right ..)

theorem volume_fits (n : Fin r → ℕ) (K : ℕ) : (∏ i,n i) < 2^(width K n) := by
  have hi := Finset.prod_le_prod' (s:=Finset.univ) (f:=n) (g:=fun _ => 2^(largest n).size)
    fun i _ => (side_le n i).trans (Nat.le_of_lt (Nat.lt_size_self _))
  have base : (∏ i,n i) ≤ 2^((largest n).size*r) := by simpa [pow_mul] using hi
  apply base.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  unfold width
  rw [Nat.mul_comm]
  omega

theorem sum_fits (n : Fin r → ℕ) (K : ℕ) : (∑ i,n i)<2^(width K n) := by
  cases r with
  | zero => simp
  | succ r =>
    have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => side_le n i)
    have sm : (∑ i,n i)≤(r+1)*largest n := by simpa using hi
    have q : 1≤(largest n).size := by
      by_contra! no
      have qz : (largest n).size=0 := by omega
      have small := Nat.lt_size_self (largest n)
      rw [qz,pow_zero] at small
      have two : 2≤largest n := le_max_left ..
      omega
    have re : r+1 ≤ 2^(r+1) := Nat.le_of_lt (Nat.lt_two_pow_self)
    have both := Nat.mul_le_mul re (Nat.le_of_lt (Nat.lt_size_self (largest n)))
    rw [←pow_add] at both
    apply (sm.trans both).trans_lt
    apply Nat.pow_lt_pow_right (by decide)
    unfold width
    nlinarith [Nat.mul_le_mul_left r q]

theorem valuation_fits (n : Fin r → ℕ) (K : ℕ) (k : Box n) :
    (factorialWeight k).factorization 2 < 2^(width K n) := by
  rw [factorialWeight,Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero (k i).val)]
  apply lt_of_le_of_lt _ (sum_fits n K)
  apply Finset.sum_le_sum
  intro i _
  have val := Nat.factorization_factorial_le_div_pred Nat.prime_two (k i).val
  exact (show (k i).val.factorial.factorization 2 ≤ (k i).val by simpa using val).trans (Nat.le_of_lt (k i).isLt)

theorem working_fits (n : Fin r → ℕ) (K : ℕ) (a : Word K) : a.val < 2^(width K n) :=
  (ZMod.val_lt a).trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem coordinate_fits (n : Fin r → ℕ) (K : ℕ) (i : Fin r) : n i<2^(width K n) :=
  lt_of_le_of_lt (Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (sum_fits n K)

end Paper7.DenseNewton.AddressArithmetic
#print axioms Paper7.DenseNewton.AddressArithmetic.volume_fits
#print axioms Paper7.DenseNewton.AddressArithmetic.valuation_fits
#print axioms Paper7.DenseNewton.AddressArithmetic.working_fits
