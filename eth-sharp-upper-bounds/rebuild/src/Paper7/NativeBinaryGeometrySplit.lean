import Paper7.NativeBinaryPaddedCodec
import Paper7.NativeBinaryWords

/-! The tile and within-tile index are actual slices of the original
physical-coordinate field. They need no separately supplied decoder. -/
namespace Paper7.NativeBinaryGeometrySplit
open NativeBinary

theorem low_split (lo hi x:ℕ):
    BitStream.low (lo+hi) x []=BitStream.low lo x []++BitStream.low hi (x/2^lo) []:=by
  induction lo generalizing x with
  | zero=>simp only [Nat.zero_add,BitStream.low,pow_zero,Nat.div_one,List.nil_append]
  | succ lo ih=>
    rw [show lo+1+hi=(lo+hi)+1 by omega,BitStream.low,BitStream.low,List.cons_append,ih]
    rw [Nat.div_div_eq_div_mul,pow_succ, Nat.mul_comm 2 (2^lo)]

theorem padded_split (lo hi x:ℕ):
    (BitStream.low (lo+hi) x []).reverse=
      (BitStream.low hi (x/2^lo) []).reverse++(BitStream.low lo (x%2^lo) []).reverse:=by
  rw [low_split,List.reverse_append,low_mod]

theorem padded_zero_extension (lo hi x:ℕ) (bound:x<2^lo):
    (BitStream.low (lo+hi) x []).reverse=
      List.replicate hi false++(BitStream.low lo x []).reverse:=by
  rw [padded_split,Nat.div_eq_of_lt bound,Nat.mod_eq_of_lt bound,low_zero,List.reverse_replicate]

theorem physical_parts (lo hi r q:ℕ) (small:r<2^lo):
    (BitStream.low (lo+hi) (r+2^lo*q) []).reverse=
      (BitStream.low hi q []).reverse++(BitStream.low lo r []).reverse:=by
  rw [padded_split]
  have rem:(r+2^lo*q)%2^lo=r:=by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  have quot:(r+2^lo*q)/2^lo=q:=by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos lo),Nat.div_eq_of_lt small,Nat.zero_add]
  rw [rem,quot]

#print axioms padded_split
#print axioms physical_parts
end Paper7.NativeBinaryGeometrySplit
