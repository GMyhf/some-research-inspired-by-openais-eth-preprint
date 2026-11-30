import NativeModeUnadvised
import NativeModeFoundation

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.T2ModeMachine
open Paper7 NativeDfsControl.Files NativeDfsActive
open NativeDfsActive.History (maximum declarationSize)
open PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata
open scoped BigOperators

/-- Literal request constructor shared by the frozen one-mode sender and the
later rectangular counter/guard. This has no prepended degree table or scale. -/
theorem frozen_five_source (a : Environment) :
    a.five_source = pair (pair (tally a.p) (tally (a.d+1)))
      (NativeBucket.Width.RawMenu.modeJob ⟨a.m.a,a.m.d⟩).src := rfl

/-- Connect the frozen executable one-mode sender to the later actual
Boolean-mask sum, without replacing its full Jet reply by a scalar.
This statement is for the actual unpadded positive-wire mode satisfying
the measured space/precision and source-syntax hypotheses. -/
theorem frozen_one_mode_native_mask (c : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b C d : Nat,
      ∀ (a : ActiveMode c) (k L : Nat), SourceSyntax a.a k L →
      let P := A*(a.a.graph.E+a.a.graph.ell+declarationSize a.a.graph+1)^e
      let U := B*(NativeVertexCall.inputCap a.a.graph+1)^b
      let G := C*(a.a.five_source.length+1)^d
      let y := ∑ q ∈ Finset.range (2^a.a.graph.E),
        ∏ i : Fin (a.a.graph.V+a.a.graph.H),
          a.a.dataValue (CircuitBlocks.Boundary.BlockEntry.digits a.a.graph.E q) i
      ∃ t : Nat,
        (t : ℝ) ≤ G+1+(P : ℝ)*(((2^(L*k)+1)*U : Nat)+1 : ℝ)*
          (2 : ℝ)^((K : ℝ)*CircuitBlocks.fee a.a.graph.E (maximum a.a.graph)) ∧
        NativeDfsControl.FileCall.Returns Z o (Fields.word a.a.five_source)
          (Fields.word (words a.a.graph.p a.a.graph.ell
            (finiteReads a.a.graph.p a.a.graph.ell y))) t
          (max G (P+4096*U)) := by
  obtain ⟨Z,o,A,e,K,B,b,C,d,run⟩ := measured_without_parameters c
  refine ⟨Z,o,A,e,K,B,b,C,d,?_⟩
  intro a k L hs
  have h := run a k L hs
  dsimp only at h ⊢
  have eq : a.raw.job.original =
      ∑ q ∈ Finset.range (2^a.a.graph.E),
        ∏ i : Fin (a.a.graph.V+a.a.graph.H),
          a.a.dataValue (CircuitBlocks.Boundary.BlockEntry.digits a.a.graph.E q) i :=
    native_mask_value_sum a.a
  rw [eq] at h
  exact h

#print axioms frozen_five_source
#print axioms frozen_one_mode_native_mask
end SharpETH.Compact.T2ModeMachine

