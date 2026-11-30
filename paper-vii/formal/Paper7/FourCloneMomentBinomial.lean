import Paper7.FourCloneMomentAcquisition
import Paper7.LowerNewtonPascal
import Paper7.NativeBinaryWords
import Paper7.NativeBinaryMultiplyPrice

/-! Construct the actual last-node kernel coefficient by the existing
square Pascal circuit over the native words. The width bound also
applies along the entire computation on integer input. -/
namespace Paper7.FourCloneMoment
open FinitePrecision LowerNewton NativeBinary
def topIndex (a:ℕ):ℕ:=2^(a+1)-1
def centralIndex (a:ℕ):ℕ:=2^a
def kernelTable (a p:ℕ):=pascal (R:=Word p) (centralIndex a) (topIndex a)
def kernelMagnitude (a p:ℕ):Word p:=(kernelTable a p).rows[Fin.last (topIndex a)][Fin.last (centralIndex a)]
theorem magnitude (a p:ℕ):kernelMagnitude a p=((Kernel.binomial a).natAbs:Word p):=by
  unfold kernelMagnitude kernelTable;rw [pascal_value];simp [Kernel.binomial,topIndex,centralIndex]
theorem binomial_additions (a p:ℕ):(kernelTable a p).additions≤2*(2^a)^2:=by
  rw [kernelTable,pascal_cost];unfold topIndex centralIndex;rw [pow_succ];have le:=Nat.sub_le (2^a*2) 1
  exact (Nat.mul_le_mul_right _ le).trans_eq (by ring)
theorem binomial_heights (a:ℕ) (i:Fin (topIndex a+1)) (j:Fin (centralIndex a+1)):
    (pascal (R:=ℕ) (centralIndex a) (topIndex a)).rows[i][j]<2^(2*2^a):=by
  rw [pascal_value];change i.val.choose j.val<_
  apply (Nat.choose_le_two_pow i.val j.val).trans_lt;apply Nat.pow_lt_pow_right (by decide:1<2)
  apply i.isLt.trans_eq;unfold topIndex;rw [pow_succ];have pos:=Nat.two_pow_pos a;omega
def wordCharge (w:ℕ):ℕ:=30*(w+1)^2
theorem bit_prices (w a b d s:ℕ) (c:Bool):
    (addRows w a b d s c).length≤wordCharge w ∧ (subRows w a b d s).length≤wordCharge w ∧
    (mulRows w w a b d s).length≤wordCharge w:=by
  rw [add_length,sub_length,mul_length];unfold wordCharge;constructor
  · nlinarith
  · constructor <;>nlinarith
end Paper7.FourCloneMoment
#print axioms Paper7.FourCloneMoment.magnitude
#print axioms Paper7.FourCloneMoment.bit_prices
