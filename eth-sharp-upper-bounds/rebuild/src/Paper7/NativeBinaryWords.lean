import Paper7.NativeBinarySubtract
import Paper7.FinitePrecisionWord

/-! Connect physical little-endian blocks to the original residue words,
including all width-zero and overflow cases. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat FinitePrecision

theorem low_digits (w x : ℕ) :
    BitStream.low w x []=List.ofFn (fun i : Fin w=>x.testBit i) := by
  induction w generalizing x with
  | zero=>rfl
  | succ w ih=>
    rw [BitStream.low,List.ofFn_succ,ih]
    congr 1
    · simp [Nat.testBit_eq_decide_div_mod_eq]
    · apply congrArg List.ofFn
      funext i
      exact (Nat.testBit_succ x i).symm

theorem low_mod (w x : ℕ) : BitStream.low w (x%2^w) []=BitStream.low w x [] := by
  rw [low_digits,low_digits]
  apply congrArg List.ofFn
  funext i
  simp [Nat.testBit_mod_two_pow,i.isLt]

def encode (w : ℕ) (x : Word w) := BitStream.low w x.val []

theorem encode_cast (w x : ℕ) : encode w (x:Word w)=BitStream.low w x [] := by
  rw [encode,ZMod.val_natCast,low_mod]

theorem encode_add (x y : Word w) : encode w (x+y)=BitStream.low w (x.val+y.val) [] := by
  rw [encode,ZMod.val_add,low_mod]

theorem encode_mul (x y : Word w) : encode w (x*y)=BitStream.low w (x.val*y.val) [] := by
  rw [encode,ZMod.val_mul,low_mod]

theorem subtract_cast (x y : Word w) :
    ((x.val+(2^w-1-y.val)+1:ℕ):Word w)=x-y := by
  have hy:=ZMod.val_lt y
  have total : x.val+(2^w-1-y.val)+1+y.val=x.val+2^w:=by omega
  apply eq_sub_iff_add_eq.mpr
  conv_lhs => rhs;rw [←ZMod.natCast_zmod_val y]
  rw [←Nat.cast_add,total,Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]

theorem encode_sub (x y : Word w) :
    encode w (x-y)=BitStream.low w (x.val+(2^w-1-y.val)+1) [] := by
  rw [←subtract_cast,encode_cast]

theorem word_add (w a b d s : ℕ) (m : ℤ→Bool) (x y : Word w)
    (ha : a+w≤d) (hb : b+w≤d) (hs : d+w≤s)
    (ax : view m a w=encode w x) (by_ : view m b w=encode w y) :
    view (rows 0 m (addRows w a b d s false)) d w=encode w (x+y) := by
  rw [encode_add]
  simpa only [BitStream.digit,Bool.false_eq_true,if_false,Nat.add_zero] using
    add_value w a b d s x.val y.val m false ha hb hs ax by_

theorem word_sub (w a b d s : ℕ) (m : ℤ→Bool) (x y : Word w)
    (ha : a+w≤d) (hb : b+w≤d) (hs : d+2*w≤s)
    (ax : view m a w=encode w x) (by_ : view m b w=encode w y) :
    view (rows 0 m (subRows w a b d s)) (d+w) w=encode w (x-y) := by
  rw [encode_sub]
  exact sub_value w a b d s x.val y.val m ha hb hs (ZMod.val_lt y) ax by_

theorem word_mul (w a b d s : ℕ) (m : ℤ→Bool) (x y : Word w)
    (ha : a+w≤d) (hb : b+w≤d) (hs : acc d w w+w≤s)
    (ax : view m a w=encode w x) (by_ : view m b w=encode w y) :
    view (rows 0 m (mulRows w w a b d s)) (acc d w w) w=encode w (x*y) := by
  rw [encode_mul]
  exact mul_value w w a b d s x.val y.val m ha hb hs (ZMod.val_lt y) ax by_

#print axioms word_add
#print axioms word_sub
#print axioms word_mul
end Paper7.NativeBinary
