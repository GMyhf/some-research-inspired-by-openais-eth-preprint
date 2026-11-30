import Paper7.NativeBinaryMemory
import Paper7.FinitePrecisionUniversalBits

/-! The fresh threshold guesses are the original independent Boolean
witness digits. Reversal changes their tape order, with no multiplicity. -/
namespace Paper7.NativeBinary

theorem number_low (w : ℕ) (y : Fin w→Bool) :
    BitStream.low w (FiniteThreshold.number y) []=List.ofFn (fun i=>y i.rev) := by
  rw [low_digits]
  apply congrArg List.ofFn
  funext i
  have repr : FiniteThreshold.digits w (FiniteThreshold.number y)=y:=by
    apply FiniteThreshold.number_injective w
    exact FiniteThreshold.number_digits w _ (FiniteThreshold.number_lt y)
  have digit:=UniversalGenerator.digits_bit w (FiniteThreshold.number y) (FiniteThreshold.number_lt y) i.rev
  rw [repr] at digit
  have index : w-1-i.rev.val=i.val:=by simp only [Fin.val_rev];omega
  rw [index] at digit
  exact digit.symm

#print axioms number_low
end Paper7.NativeBinary
