import Paper7.OrdinaryMenuDigitPower

/-! A physical bit language with one counting call and a uniform
nonadaptive reduction for every count has the stated decision power. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem digit_class {K:Files.Word→Bool} (one:Nonempty (CountingLanguage.OneCount K))
    (hard:∀F:Input→ℕ,SharpP F→CountCases.TableReduction K F):DigitClass K:=by
  obtain ⟨machine⟩:=one
  obtain ⟨mem,classes⟩:=OraclePost.complete machine hard
  exact ⟨⟨machine⟩,hard,mem,classes,CountCases.equivalence machine hard⟩

end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit
