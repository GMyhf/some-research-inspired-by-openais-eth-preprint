import FixedFinalBankSplice
import TypedMetadataSeam

set_option maxHeartbeats 2500000

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open CanonicalDispatch CodeNormalization Concrete PreparedBank SharpETH.Ordinary

/-- Construct the actual descriptor from the original eligible input. -/
theorem hard_native_producer (k : Nat) :
    Computes (fun i : HardInput k=>src i.val) (fun i=>(hardDescriptor k i).source) := by
  apply hard_producer_from_metadata_bytes k
  intro i
  let cs := hardClauses k i
  let h := hardClauseProperties k i
  let hp := hard_n_positive i.val i.property.2.1
  let guard := concrete_arity_guard cs h.1 h.2.1 hp k (inputWidth (hardAsPos k i))
  exact normalized_metadata_exact (max k 3) (hardCP k i) i.val.exactRows
    i.property.1 h.1 h.2.1 guard

/-- One fixed ordinary machine for every density: exact #SAT word and
the sharp fixed-density upper bound certify the same physical run. -/
theorem sharp_fixed_density (k : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ B e K : ℕ,
      ∀ i : CanonicalDispatch.Input, physicallyCanonical i.rows → widthOK k i →
        ∀ density : ℝ, 0 ≤ density →
        (easyRows i.rows = false → (i.F.card : ℝ) ≤ density * i.n) →
        let P := B*(size i)^e
        ∃ t : ℕ, (t : ℝ) ≤ (P : ℝ)*(2 : ℝ)^(exponent k K i density) ∧
          FileCall.Returns Z o (Fields.word (src i)) (Fields.word (out i)) t P :=
  fixed_from_hard_producer k (hard_native_producer k)

#print axioms hard_native_producer
#print axioms sharp_fixed_density
end SharpETH.Fixed.ConcreteNative
