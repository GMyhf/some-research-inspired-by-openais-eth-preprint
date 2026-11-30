import Paper7.NativeBinaryThresholdDigits
import Paper7.NativePublicBinaryField
import Paper7.NativeFieldChoiceLoop

/-! Every actual finite field has one canonical numerical value and
exactly its original bits; leading zeroes and width zero are preserved. -/
namespace Paper7.NativeBinaryFieldNumber
open NativeBinary CircuitLanguages.Preparation

theorem canonical (m:ℤ→Bool) (a h:ℕ):
    view m a h=(BitStream.low h (ResidueSlices.number m a h) []).reverse:=by
  rw [ResidueSlices.number,number_low,NativePublicBinary.reverse_ofFn,view_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Fin.rev_rev,ResidueSlices.rawBits]

theorem exact (m:ℤ→Bool) (a h x:ℕ) (bound:x<2^h)
    (raw:view m a h=(BitStream.low h x []).reverse):ResidueSlices.number m a h=x:=by
  have same: (BitStream.low h (ResidueSlices.number m a h) []).reverse=(BitStream.low h x []).reverse:=
    (canonical m a h).symm.trans raw
  exact (NativeFieldChoice.padded_injective h _ x (FiniteThreshold.number_lt _) bound).mp same

#print axioms canonical
#print axioms exact
end Paper7.NativeBinaryFieldNumber
