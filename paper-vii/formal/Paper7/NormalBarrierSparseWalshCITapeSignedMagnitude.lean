import Paper7.NormalBarrierSparseWalshCITapeMomentNormalize
import Paper7.AlgebraPermissionGaussianSignedWord
import Paper7.MainUniformBinaryOrder

/-! Read the actual signed top bit, take an ordinary modular negative
when needed, and compare the resulting nonnegative registers. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SignedTape
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers

theorem abs_ {α:Type} {s:α→Word} {k:α→ℕ} {z:α→ℤ} (sz:N s k) (raw:Words.Out s (fun x=>k x+1) z)
    (fits:∀x,(z x).natAbs<2^k x):Words.Out s (fun x=>k x+1) (fun x=>((z x).natAbs:ℤ)) := by
  let bits:=fun (x:α) (j:Fin (k x+1))=>((z x:FinitePrecision.Word (k x+1)).val).testBit j.val
  have ds:Computes s (fun x=>List.ofFn (bits x)):=raw.congr (fun x=>NativeBinary.low_digits _ _)
  have neg:Computes s (fun x=>[decide (z x<0)]):=by
    apply (FilterRank.bit_ s (fun x=>k x+1) bits (fun x=>Fin.last (k x)) ds sz).congr
    intro x;exact congrArg List.singleton (PermissionGaussianSignedWord.high _ _ (fits x))
  have minus_:=Words.arithmetic s _ _ _ .sub (Taylor.zero_ s _ (plus sz (const s 1))) raw
  apply (Loops.choose neg minus_ raw).congr
  intro x;dsimp only;rw [Int.natCast_natAbs];by_cases below:z x<0
  · simp [below,Words.operation,abs_of_neg below]
  · simp [below,abs_of_nonneg (le_of_not_gt below)]

theorem threshold {α:Type} {s:α→Word} {k:α→ℕ} {z u:α→ℤ} (sz:N s k)
    (a:Words.Out s (fun x=>k x+1) z) (b:Words.Out s (fun x=>k x+1) u)
    (az:∀x,(z x).natAbs<2^k x) (bz:∀x,(u x).natAbs<2^k x):
    Computes s (fun x=>[decide (|z x|≤2*|u x|)]) := by
  let width:=fun x=>k x+1
  have absA:=abs_ sz a az;have absB:=abs_ sz b bz
  have doubled:Words.Out s width (fun x=>((2*(u x).natAbs:ℕ):ℤ)):=by
    apply (Words.arithmetic s width _ _ .add absB absB).congr;intro x
    simp [Words.operation,two_mul]
  have lt_:Computes s (fun x=>[decide (2*(u x).natAbs<(z x).natAbs)]):=BinaryOrder.less_ s width _ _
    (fun x=>by change 2*_<2^(k x+1);rw [pow_succ];have h:=bz x;omega)
    (fun x=>(az x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) doubled absA
  apply (Loops.choose lt_ (constant s [false]).computes (constant s [true]).computes).congr
  intro x
  have equiv:|z x|≤2*|u x|↔¬2*(u x).natAbs<(z x).natAbs:=by rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs];omega
  by_cases h:2*(u x).natAbs<(z x).natAbs <;>simp [equiv,h]

end Paper7.NormalBarrier.SparseWalshCI.SignedTape
#print axioms Paper7.NormalBarrier.SparseWalshCI.SignedTape.threshold

