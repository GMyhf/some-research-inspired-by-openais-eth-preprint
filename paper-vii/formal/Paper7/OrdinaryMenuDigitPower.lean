import Paper7.OrdinaryMenuOracleClasses

/-! The original three machine properties for one total physical bit language.
The source format of the bit is specified by each concrete menu theorem. -/
namespace Paper7.OrdinaryMenuPublic
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure DigitClass (L:Files.Word→Bool):Prop where
  one:Nonempty (CountingLanguage.OneCount L)
  nonadaptive:∀F:Input→ℕ,SharpP F→CountCases.TableReduction L F
  member:OraclePost.CountingDecision (fun x=>L (Fields.bits x)=true)
  decides:∀K:Language,OraclePost.PolynomialDecision L K↔OraclePost.CountingDecision K
  ordinary:Prints id (fun a=>[L a])↔CountsInFP
end Paper7.OrdinaryMenuPublic
