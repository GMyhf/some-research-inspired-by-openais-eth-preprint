import Paper7.OrdinaryMenuOriginalBoundaryTable
import Paper7.OrdinaryMenuExplicitClassPower

/-! A single total query language at the fixed declared-name bound
agrees with every small retained position and every large retained position.
It decides the original counting-oracle class and recovers each counting
function nonadaptively on every binary input. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive.Original
open NativeDfsControl NativeDfsControl.Files
variable {δ:ℕ} (three:3≤δ)
theorem exact_class (C e:ℕ) (co:0<C) (exp:0<e):
    ∃T:Files.Word→Bool,SmallCorrect δ T ∧ LargeCorrect (δ:=δ) three C e T ∧ DigitClass T:=by
  obtain ⟨T,sm,lg,one,hard,_⟩:=oracle_table (δ:=δ) three C e co exp
  exact ⟨T,sm,lg,digit_class one hard⟩
#print axioms exact_class
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive.Original
