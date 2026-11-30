import CanonicalCountWord
import Paper7.NativeBinaryWords

namespace SharpETH.Output
open Paper7

theorem read_full (xs : List Bool) :
    BitStream.readLow xs.length xs = some (value xs, []) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [BitStream.readLow,value,ih]

theorem encoded_value (w : ℕ) (x : FinitePrecision.Word w) :
    value (NativeBinary.encode w x) = x.val := by
  have h := read_full (NativeBinary.encode w x)
  have size : (NativeBinary.encode w x).length = w := by
    simp [NativeBinary.encode,BitStream.low_length]
  rw [size,NativeBinary.encode,BitStream.low_inverse w x.val (ZMod.val_lt x) []] at h
  exact (congrArg Prod.fst (Option.some.inj h)).symm

theorem shift_of_exact_product {n u count : ℕ} (w : FinitePrecision.Word (n+1))
    (fits : w.val*2^u < 2^(n+1))
    (residue : (w*((2^u : ℕ) : FinitePrecision.Word (n+1))).val = count) :
    2^u*value (NativeBinary.encode (n+1) w) = count := by
  rw [encoded_value,mul_comm]
  calc
    w.val*2^u = (w*((2^u : ℕ) : FinitePrecision.Word (n+1))).val := by
      rw [ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod,Nat.mod_eq_of_lt fits]
    _ = count := residue

#print axioms read_full
#print axioms encoded_value
#print axioms shift_of_exact_product
end SharpETH.Output
