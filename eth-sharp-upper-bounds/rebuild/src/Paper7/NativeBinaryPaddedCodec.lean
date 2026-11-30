import Paper7.NativeBinaryIntegerCodec

/-! Padded most-significant-first bit fields have the exact ordinary
residue value, including all leading zeroes and width zero. -/
namespace Paper7.NativeJetBinaryPower

theorem padded_value (w n : ℕ):exponent ((BitStream.low w n []).reverse)=n%2^w:=by
  induction w generalizing n with
  | zero=>change 0=n%1;omega
  | succ w ih=>
    rw [BitStream.low,List.reverse_cons,exponent_snoc,ih]
    have digit:(if decide (n%2=1) then 1 else 0:ℕ)=n%2:=by
      have small:=Nat.mod_lt n (by decide : 0<2)
      by_cases odd:n%2=1
      · simp [odd]
      · simp [odd];omega
    rw [digit,pow_succ,Nat.mul_comm (2^w) 2,Nat.mod_mul]
    omega

theorem padded_exact (w n : ℕ) (bound:n<2^w):exponent ((BitStream.low w n []).reverse)=n:=by
  rw [padded_value,Nat.mod_eq_of_lt bound]

#print axioms padded_value
end Paper7.NativeJetBinaryPower
