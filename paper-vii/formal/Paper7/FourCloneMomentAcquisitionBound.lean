import Paper7.FourCloneMomentPartialShift
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Integer sizes of original bounded-table acquisition, before
any native quotient or division. The sum of the queried column
weights is at most the number of Boolean column assignments times
one binomial weight per shifted endpoint. -/
namespace Paper7.FourCloneMoment.Bounds
open scoped BigOperators
theorem baseline {Z M L k:ℕ} (fit:Z≤2^M*(2^(2*L))^k) (ports:L*k≤3*M):Z≤2^(7*M):=by
  rw [←pow_mul,←pow_add] at fit;apply fit.trans;apply Nat.pow_le_pow_right (by decide)
  calc M+2*L*k=M+2*(L*k):=by ring
       _≤M+2*(3*M):=Nat.add_le_add_left (Nat.mul_le_mul_left _ ports) _
       _=7*M:=by ring
theorem moment {Z S M L b:ℕ} (zero:Z≤2^(7*M)) (input:S≤Z*L^(b+1)) (ord:b+1≤L):
    S≤2^(7*M+L*(L.log2+1)):=by
  have lb:L≤2^(L.log2+1):=(Nat.lt_log2_self).le
  have hpow:L^(b+1)≤2^(L*(L.log2+1)):=by
    calc L^(b+1)≤(2^(L.log2+1))^(b+1):=Nat.pow_le_pow_left lb _
         _≤(2^(L.log2+1))^L:=Nat.pow_le_pow_right (Nat.two_pow_pos _) ord
         _=2^(L*(L.log2+1)):=by rw [←pow_mul,Nat.mul_comm]
  rw [pow_add];exact input.trans (Nat.mul_le_mul zero hpow)
theorem exact_word {Z p M L:ℕ} (size:Z≤2^(7*M+L*(L.log2+1))) (room:7*M+L*(L.log2+1)<p):
    ((Z:FinitePrecision.Word p).val)=Z:=by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (size.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) room))]
end Paper7.FourCloneMoment.Bounds
#print axioms Paper7.FourCloneMoment.Bounds.baseline
#print axioms Paper7.FourCloneMoment.Bounds.exact_word
