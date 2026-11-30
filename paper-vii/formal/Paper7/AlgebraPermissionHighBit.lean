import Paper7.AlgebraPermissionFourDeterminant
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas

/-! Exact factorial/popcount multiplier and its effect on the full-rank
parity matrix, without discarding its odd unit. -/
namespace Paper7.PermissionHighBit
open Finset PermissionFourDeterminant
open scoped Nat
def ones (n:ℕ):ℕ:=(Nat.digits 2 n).sum
def multiplier (n:ℕ):ℕ:=n.factorial*2^ones n

theorem count_ones (n:ℕ):ones n=(Nat.digits 2 n).count 1:=by
  have each:∀x∈Nat.digits 2 n,x=0 ∨ x=1:=fun x h=>by have :=Nat.digits_lt_base (by decide:1<2) h;omega
  unfold ones
  generalize eq:Nat.digits 2 n=L at *
  clear eq
  induction L with
  | nil=>rfl
  | cons x xs ih=>
    have recur:xs.sum=xs.count 1:=ih (fun y h=>each y (List.mem_cons_of_mem _ h))
    rcases each x List.mem_cons_self with rfl|rfl <;> simp [recur,Nat.add_comm]

theorem valuation (n:ℕ):n.factorial.factorization 2+ones n=n:=by
  have fact:=Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  have low:(Nat.digits 2 n).sum≤n:=by simpa only [Nat.ofDigits_digits] using Nat.sum_le_ofDigits (Nat.digits 2 n) (by decide:1≤2)
  simp only [show 2-1=1 by decide,one_mul] at fact;unfold ones;omega

theorem exact_ (n:ℕ):∃u,Odd u ∧ multiplier n=2^n*u:=by
  let u:=ordCompl[2] n.factorial
  have no:¬2∣u:=Nat.not_dvd_ordCompl Nat.prime_two n.factorial_ne_zero
  have odd:Odd u:=Nat.odd_iff.mpr (by have :=(Nat.dvd_iff_mod_eq_zero ..).not.mp no;omega)
  have base:2^n.factorial.factorization 2*u=n.factorial:=Nat.ordProj_mul_ordCompl_eq_self n.factorial 2
  refine ⟨u,odd,?_⟩
  calc
    multiplier n = (2^n.factorial.factorization 2*u)*2^ones n := congrArg (· * 2^ones n) base.symm
    _ = 2^(n.factorial.factorization 2+ones n)*u := by rw [pow_add];ring
    _ = 2^n*u := by rw [valuation]

theorem shifted (j a:ℕ):(multiplier j*a).testBit j=a.testBit 0:=by
  obtain ⟨u,odd,eq⟩:=exact_ j
  rw [eq,Nat.mul_assoc,Nat.testBit_two_pow_mul]
  simp only [ge_iff_le,le_refl,decide_true,Bool.true_and,Nat.sub_self]
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
  simp only [pow_zero,Nat.div_one]
  rw [Nat.mul_mod,Nat.odd_iff.mp odd,one_mul,Nat.mod_mod]

theorem logarithmic (n:ℕ)(pos:0<n):ones n≤Nat.log 2 n+1:=by
  have le:(Nat.digits 2 n).count 1≤(Nat.digits 2 n).length:=List.count_le_length
  rw [count_ones];exact le.trans_eq (Nat.digits_len 2 n (by decide) (Nat.ne_of_gt pos))

#print axioms count_ones
#print axioms valuation
#print axioms exact_
#print axioms shifted
end Paper7.PermissionHighBit
