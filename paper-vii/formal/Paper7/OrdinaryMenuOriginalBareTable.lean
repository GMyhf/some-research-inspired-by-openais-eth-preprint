import Paper7.OrdinaryMenuOriginalBareBits
import Paper7.OrdinaryMenuBareFixedReduction

/-! One threshold-bit language on the original bare sign source at all
orders. The very same language has the one-count upper bound and the
nonadaptive parsimonious lower reduction on every binary input. -/
namespace Paper7.OrdinaryMenuPublic.FixedSigns.Original
open LiteralFiles LiteralFiles.Explicit NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem oracle_table:∃T:Files.Word→Bool,SmallCorrect T ∧ (∀q:Query,T (address_ q)=answer q) ∧
    Nonempty (CountingLanguage.OneCount T) ∧
    (∀F:Input→ℕ,SharpP F→CountCases.TableReduction T F) ∧ (Prints id (fun x=>[T x]) ↔ CountsInFP):=by
  obtain ⟨T,⟨one⟩,small,large⟩:=one_all
  have hard:∀F:Input→ℕ,SharpP F→CountCases.TableReduction T F:=all_counts (fun q _=>large q)
  exact ⟨T,small,large,⟨one⟩,hard,CountCases.equivalence one hard⟩

#print axioms oracle_table
end Paper7.OrdinaryMenuPublic.FixedSigns.Original
