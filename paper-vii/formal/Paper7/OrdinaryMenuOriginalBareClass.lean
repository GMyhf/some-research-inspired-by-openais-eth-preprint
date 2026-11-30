import Paper7.OrdinaryMenuOriginalBareTable
import Paper7.OrdinaryMenuExplicitClassPower

/-! The same total bit algorithm covers actual small fixed-topology hosts
and the original parsimonious-hard directed Hamiltonian permission instances. -/
namespace Paper7.OrdinaryMenuPublic.FixedSigns.Original
open NativeDfsControl NativeDfsControl.Files LiteralFiles LiteralFiles.Explicit
theorem exact_class : ∃T:Files.Word→Bool,SmallCorrect T ∧ (∀q:Query,T (address_ q)=answer q) ∧ DigitClass T:=by
  obtain ⟨T,small,large,one,hard,_⟩:=oracle_table
  exact ⟨T,small,large,digit_class one hard⟩
#print axioms exact_class
end Paper7.OrdinaryMenuPublic.FixedSigns.Original
