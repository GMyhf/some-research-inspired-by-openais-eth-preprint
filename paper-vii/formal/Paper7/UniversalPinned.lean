import Paper7.UniversalProjection
import Paper7.TruthPins

namespace Paper7.UniversalPinned

open UniversalExecution DefinitionalCNF

noncomputable def formula (s : ℕ) (x : Input s → Bool) :=
  TruthPins.formula (UniversalOutput.verifier s) x

theorem actual_count (s : ℕ) (x : Input s → Bool) :
    Nat.card {y : Input s⊕Fin (UniversalOutput.verifier s).length → Bool // Holds (formula s x) y}=
      if (UniversalOutput.verifier s).eval x then 1 else 0 :=
  TruthPins.exact_count (UniversalOutput.verifier s) x

theorem width_three (s : ℕ) (x : Input s → Bool) :
    (formula s x).length≤4*(UniversalOutput.verifier s).length+1+Fintype.card (Input s) ∧
    ∀ c∈formula s x,c.length≤3 :=
  TruthPins.formula_size (UniversalOutput.verifier s) x

theorem polynomial_clauses : ∃ C d,∀ s (x : Input s → Bool),
    (formula s x).length≤C*(s+1)^d := by
  obtain ⟨C,d,h⟩ := PolynomialBounds.add
    (PolynomialBounds.add (PolynomialBounds.mul (PolynomialBounds.const 4) UniversalSize.verifier_bounded)
      (PolynomialBounds.const 1)) UniversalSize.inputs_bounded
  exact ⟨C,d,fun s x => (width_three s x).1.trans (h s)⟩

#print axioms actual_count
#print axioms width_three
#print axioms polynomial_clauses

end Paper7.UniversalPinned
