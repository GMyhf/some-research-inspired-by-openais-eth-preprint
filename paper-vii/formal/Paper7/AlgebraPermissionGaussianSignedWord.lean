import Paper7.AlgebraPermissionDivisionSign
import Paper7.NativeBinaryWords
import Paper7.NativeBinaryBitwise

/-! Signed full-width residue words in the Bareiss table. Inside the
proved symmetric range their top input bit is the true integer sign.
Taking a conditional modular negative gives the exact magnitude. -/
namespace Paper7.PermissionGaussianSignedWord
open FinitePrecision NativeBinary PermissionDivisionSign WordSimulation.MultiTape Interpreter Flat

theorem high (k:ℕ) (z:ℤ) (bound:z.natAbs<2^k):
    ((z:Word (k+1)).val).testBit k=neg z:=by
  let M:=2^k
  have pos:0<M:=Nat.two_pow_pos _
  have hm:2^(k+1)=M+M:=by rw [pow_succ];dsimp [M];omega
  have hb:-(M:ℤ)<z ∧ z<(M:ℤ):=by
    have h:|z|<(M:ℤ):=by rw [Int.abs_eq_natAbs];exact_mod_cast bound
    exact abs_lt.mp h
  have big:((2^(k+1):ℕ):ℤ)=(M:ℤ)+M:=by exact_mod_cast hm
  have residue:=ZMod.val_intCast (n:=2^(k+1)) z
  by_cases below:z<0
  · have lo:0≤z+(2^(k+1):ℕ):=by rw [big];omega
    have hi:z+(2^(k+1):ℕ)<(2^(k+1):ℕ):=by omega
    have r:z%(2^(k+1):ℕ)=z+(2^(k+1):ℕ):=by
      calc _=(z+(2^(k+1):ℕ))%(2^(k+1):ℕ):=(Int.add_emod_right ..).symm
           _=_:=Int.emod_eq_of_lt lo hi
    rw [r,big] at residue
    have rng:M≤(z:Word (k+1)).val ∧ (z:Word (k+1)).val<M+M:=by omega
    have div:(z:Word (k+1)).val/M=1:=Nat.div_eq_of_lt_le (by simpa using rng.1) (by simpa [two_mul] using rng.2)
    rw [Nat.testBit_eq_decide_div_mod_eq];change decide (_/M%2=1)=_
    rw [div];simp [neg,below]
  · have lo:0≤z:=by omega
    have hi:z<(2^(k+1):ℕ):=by rw [big];omega
    rw [Int.emod_eq_of_lt lo hi] at residue
    have rng:(z:Word (k+1)).val<M:=by omega
    rw [Nat.testBit_eq_decide_div_mod_eq];change decide (_/M%2=1)=_
    rw [Nat.div_eq_of_lt rng];simp [neg,below]

theorem memory_sign (w a:ℕ) (m:ℤ→Bool) (z:ℤ) (bound:z.natAbs<2^w)
    (v:view m a (w+1)=encode (w+1) (z:Word (w+1))):
    m (a+w:ℕ)=neg z:=by
  have bit:=(low_at ..).mp v (Fin.last w)
  exact bit.trans (high w z bound)

theorem magnitude (w:ℕ) (z:ℤ):
    (if neg z then -(z:Word w) else (z:Word w))=(z.natAbs:Word w):=by
  by_cases h:z<0
  · rw [show neg z=true by simp [neg,h],if_pos rfl,←Int.cast_neg]
    have eq:-z=(z.natAbs:ℤ):=by rw [←Int.abs_eq_natAbs,abs_of_neg h]
    rw [eq,Int.cast_natCast]
  · simp only [neg,h,decide_false,Bool.false_eq_true,if_false]
    have eq:z=(z.natAbs:ℤ):=by rw [←Int.abs_eq_natAbs,abs_of_nonneg (by omega)]
    conv_lhs=>rw [eq,Int.cast_natCast]

theorem signed (w:ℕ) (z:ℤ):
    (if neg z then -(z.natAbs:Word w) else (z.natAbs:Word w))=(z:Word w):=by
  rw [←magnitude w z];cases neg z <;> simp

#print axioms high
#print axioms memory_sign
#print axioms magnitude
end Paper7.PermissionGaussianSignedWord
