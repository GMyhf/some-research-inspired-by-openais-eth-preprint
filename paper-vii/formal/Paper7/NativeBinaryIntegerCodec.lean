import Paper7.NativeJetIntegerSource
import Mathlib.Data.Nat.Size

/-! The binary exponent and signed-integer sources are the ordinary
most-significant-first bit strings. Their lengths are the true bit
sizes of the numbers, including a canonical empty magnitude for zero. -/
namespace Paper7.NativeJetBinaryPower
open NativeBinary

theorem exponent_empty:exponent []=0:=rfl

theorem exponent_snoc (bs : List Bool) (b : Bool):
    exponent (bs++[b])=2*exponent bs+if b then 1 else 0:=by
  have first:number (fun i=>NativeBinary.memory (bs++[b]) i) bs.length=exponent bs:=by
    apply number_congr
    intro i hi
    exact prefix_memory bs [b] i hi
  have last_:NativeBinary.memory (bs++[b]) bs.length=b:=by
    have same:=suffix_memory bs [b] 0
    simp only [Nat.add_zero] at same
    exact same.trans (memory_at [b] ⟨0,by simp⟩)
  unfold exponent
  rw [List.length_append,show [b].length=1 from rfl,number,first,last_]
  rfl

def binary (n : ℕ):List Bool:=n.bits.reverse

theorem binary_value (n : ℕ):exponent (binary n)=n:=by
  induction n using Nat.binaryRec' with
  | zero=>simp [binary,exponent,number]
  | bit b n valid ih=>
    unfold binary
    rw [Nat.bits_append_bit n b valid,List.reverse_cons,exponent_snoc]
    change 2*exponent (binary n)+(if b then 1 else 0)=Nat.bit b n
    rw [ih]
    cases b <;>rfl

theorem binary_length (n : ℕ):(binary n).length=n.size:=by
  simp only [binary,List.length_reverse,Nat.size_eq_bits_len]
end Paper7.NativeJetBinaryPower

namespace Paper7.NativeJetInteger
open NativeJetBinaryPower

def sign (z : ℤ):Bool:=decide (z<0)

theorem canonical (z : ℤ):integer (sign z) (binary z.natAbs)=z:=by
  rw [integer,binary_value]
  by_cases negative:z<0
  · simp only [sign,decide_eq_true negative,if_true]
    exact (Int.eq_neg_natAbs_of_nonpos negative.le).symm
  · simp only [sign,decide_eq_false negative]
    exact Int.natAbs_of_nonneg (by omega)

#print axioms NativeJetBinaryPower.binary_value
#print axioms canonical
end Paper7.NativeJetInteger
