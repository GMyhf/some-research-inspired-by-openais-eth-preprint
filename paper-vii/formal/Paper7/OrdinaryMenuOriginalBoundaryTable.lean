import Paper7.OrdinaryMenuOriginalBoundaryBits
import Paper7.OrdinaryMenuExplicitBoundaryTable

/-! One total language simultaneously answers every original spelling,
recovers every counting verifier on a precomputed question list, and
is polynomial-time decidable exactly when all counting functions are. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive.Original
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {δ:ℕ} (three:3≤δ)

theorem oracle_table (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,SmallCorrect δ T ∧ LargeCorrect (δ:=δ) three C e T ∧
      Nonempty (CountingLanguage.OneCount T) ∧
      (∀F:Input→ℕ,SharpP F→CountCases.TableReduction T F) ∧ (Prints id (fun x=>[T x]) ↔ CountsInFP):=by
  obtain ⟨T,⟨one⟩,small,large⟩:=one_all (δ:=δ) three C e
  have hard:∀F:Input→ℕ,SharpP F→CountCases.TableReduction T F:=table three C e co exp T (canonical three large)
  exact ⟨T,small,large,⟨one⟩,hard,CountCases.equivalence one hard⟩

#print axioms oracle_table
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive.Original
