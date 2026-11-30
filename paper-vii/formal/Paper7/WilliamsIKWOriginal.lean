import Paper7.WilliamsIKWTransfer
import Paper7.WilliamsIKWProtocolOriginal

/-! The two Williams implications for the original serialized C1 SAT
rates. Both decision-language lower bounds use the physical classes;
the polynomial-size arm constructs its own sum-check verifier. -/
noncomputable section
namespace Paper7.WilliamsIKW
open WilliamsHierarchy CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages

theorem original (G:ExactWidth.PolynomialCircuits):∃L:Language,NEXP L ∧ ¬Ppoly L:=
  transfer G (fun collapse L hexp=>original_protocol collapse (L:=L) hexp)

theorem original_implications:
    (ExactWidth.PolynomialCircuits→∃L:Language,NEXP L ∧ ¬Ppoly L) ∧
    (ExactWidth.RawCircuits→∃L:Language,EwithNP L ∧ ∃ε:ℝ,0<ε ∧ HardExponent L ε):=
  ⟨original,WilliamsLex.decision_lower_bound⟩

end Paper7.WilliamsIKW
#print axioms Paper7.WilliamsIKW.original
#print axioms Paper7.WilliamsIKW.original_implications
