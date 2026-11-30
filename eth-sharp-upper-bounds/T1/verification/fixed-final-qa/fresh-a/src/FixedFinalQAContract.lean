import SharpFixedDensityEndpoint

noncomputable section
namespace SharpETH.Fixed.FinalQA
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Fixed SharpETH.Fixed.CanonicalDispatch SharpETH.Fixed.CodeNormalization SharpETH.Ordinary

/-- Same run supplies output, time, and all-prefix space. Machine and
constants may depend on fixed clause width k, never on density or input.
A producer, preprocessed graph or oracle is not allowed in this type. -/
theorem unassisted_fixed_density (k : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ B e K : Nat,
      ∀ i : CanonicalDispatch.Input, physicallyCanonical i.rows → widthOK k i →
        ∀ density : ℝ, 0 ≤ density →
        (easyRows i.rows = false → (i.F.card : ℝ) ≤ density * i.n) →
        let P := B*(size i)^e
        ∃ t : Nat, (t : ℝ) ≤ (P : ℝ)*(2 : ℝ)^(exponent k K i density) ∧
          FileCall.Returns Z o (Fields.word (src i)) (Fields.word (out i)) t P := by
  exact SharpETH.Fixed.ConcreteNative.sharp_fixed_density k

#print axioms unassisted_fixed_density
end SharpETH.Fixed.FinalQA
