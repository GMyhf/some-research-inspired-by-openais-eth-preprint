import Paper7.AlgebraPermissionGaussianNegate
import Paper7.NativeBinaryPaddedCodec
import Paper7.CircuitLanguageResidueSlices
import Paper7.NativeBinaryIntegerCodec
import Paper7.NativePublicBinaryField

namespace Paper7.NativeSignedInput
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages.Preparation

def output (w d:Term h):Term h:=PermissionGaussianNegate.oT w (d.plus w)
def family (w mag n flag d:Term h):Family h:=
  .seq (ResidueSlices.word w mag n d) (PermissionGaussianNegate.emit w d flag (d.plus w))

theorem computed (w mag n flag d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:ℤ)
    (mf:mag.eval v+n.eval v≤d.eval v) (ff:flag.eval v<d.eval v)
    (small:x.natAbs<2^n.eval v)
    (raw:view m (mag.eval v) (n.eval v)=(BitStream.low (n.eval v) x.natAbs []).reverse)
    (sign:m (flag.eval v)=PermissionDivisionSign.neg x):
    let out:=rows 0 m ((family w mag n flag d).rows v)
    view out ((output w d).eval v) (w.eval v)=encode (w.eval v) (x:Word (w.eval v)) ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  let mid:=rows 0 m ((ResidueSlices.word w mag n d).rows v)
  have load_:=ResidueSlices.loaded w mag n d v m m (d.eval v) mf le_rfl (fun _ _=>rfl)
  have number_:ResidueSlices.number m (mag.eval v) (n.eval v)=x.natAbs:=by
    have bits:ResidueSlices.rawBits m (mag.eval v) (n.eval v)=FiniteThreshold.digits (n.eval v) x.natAbs:=by
      funext i
      have h:=raw
      rw [low_digits,NativePublicBinary.reverse_ofFn] at h
      have bit:=view_field m (mag.eval v) (n.eval v) _ h i
      have want:=PermissionUniversalWitness.digit (FiniteThreshold.digits (n.eval v) x.natAbs) i
      rw [FiniteThreshold.number_digits _ _ small] at want
      apply Eq.trans ?_ want.symm
      simpa only [ResidueSlices.rawBits,Fin.rev,Fin.val_mk,Nat.sub_sub,Nat.add_comm] using bit
    rw [ResidueSlices.number,bits,FiniteThreshold.number_digits _ _ small]
  rw [number_] at load_
  have value:view mid (d.eval v) (w.eval v)=encode (w.eval v) (x.natAbs:Word (w.eval v)):=
    load_.1.trans (encode_cast _ _).symm
  have bit:mid (flag.eval v)=PermissionDivisionSign.neg x:=(load_.2 _ ff).trans sign
  have neg_:=PermissionGaussianNegate.word (w.eval v) (d.eval v) (flag.eval v) (d.eval v+w.eval v)
    mid (x.natAbs:Word (w.eval v)) le_rfl (by omega) value
  rw [bit,PermissionGaussianSignedWord.signed] at neg_
  have place:(output w d).eval v=PermissionGaussianNegate.out (w.eval v) (d.eval v+w.eval v):=by
    simp only [output,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,Term.plus,Term.eval,Bin.eval,
      Term.times_value,PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]
  simp only [family,Family.rows,rows_append,PermissionGaussianNegate.printed,Term.plus,Term.eval,Bin.eval,place]
  exact ⟨neg_,fun j hj=>(PermissionGaussianNegate.before _ _ _ _ mid j (by omega)).trans (load_.2 j hj)⟩

end Paper7.NativeSignedInput
#print axioms Paper7.NativeSignedInput.computed
