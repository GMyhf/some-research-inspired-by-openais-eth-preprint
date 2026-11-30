import Paper7.PrecisionTransportScalarInjection
import Paper7.NativeBinaryGeometrySplit
import Paper7.NativeBinaryMask
import Paper7.NativeDfsFileOperations

/-! The optional additive injection writes a block of actual zero bits
below the entire source coordinate, including its occupied high zeros. -/
noncomputable section
namespace Paper7.NativeRow.LeftShift
open NativeBinary FinitePrecision FinitePrecision.SmithDigits NativeDfsControl NativeDfsControl.Files
theorem binary (p j:ℕ) (x:FinitePrecision.Word p):
    encode (j+p) (embedWord (Nat.le_add_left p j) x)=List.replicate j false++encode p x:=by
  rw [encode,embed_digits,Nat.add_sub_cancel,NativeBinaryGeometrySplit.low_split,Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
  have low:BitStream.low j (2^j*x.val) []=List.replicate j false:=by
    rw [←low_mod j,Nat.mul_mod_right,low_zero]
  rw [low];rfl
theorem physical {α:Type} (p j:α→ℕ) (x:(a:α)→FinitePrecision.Word (p a)):
    Prints (fun a=>Files.pair (tally (j a)) (encode (p a) (x a)))
      (fun a=>encode (j a+p a) (embedWord (Nat.le_add_left (p a) (j a)) (x a))):=by
  let src:=fun a=>Files.pair (tally (j a)) (encode (p a) (x a))
  have front:Prints src (fun a=>List.replicate (j a) false):=by
    apply ((copy src).first.then_ (substitute (fun a=>tally (j a)) (fun _=>[false]))).congr
    intro a;rw [←List.map_eq_flatMap,List.map_const'];simp only [tally,List.length_replicate]
  exact (front.append (copy src).second).congr (fun a=>(binary (p a) (j a) (x a)).symm)
end Paper7.NativeRow.LeftShift
#print axioms Paper7.NativeRow.LeftShift.physical
