import NativeModePadBuiltFrame
import NativeModePadPackedCallback

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsActive NativeDfsControl.Files NativeBinary PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata NativeSourceCount
open SharpETH.Compact.NeutralPadding
open scoped BigOperators Classical

/-- Actual ordinary charged padded callback from literal packed bytes,
with the fixed responsible frame builder discharged. Remaining source
syntax and legal-mode hypotheses characterize the real accepted visits. -/
theorem actual_charged_padded_packed_scalar :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b C f Q r : Nat,
    ∀ (u : DenotedMode) (h : legal u.incidences u.buffer.val.K u.deg)
      (d k L : Nat) (hd : 0<d),
      let a := u.padInput h d hd
      SourceSyntax a.a k L →
      let g := a.run.padded.graph
      let P := A*(g.E+g.ell+History.declarationSize g+1)^e
      let U := B*(NativeVertexCall.inputCap g+1)^b
      let G := C*(a.source.length+1)^f
      let H := Q*(a.source.length+a.reply.word.length+1)^r
      ∃ t : Nat,
        (t:ℝ) ≤ H+((G:ℝ)+1+(P:ℝ)*(((2^(max (L*k) 1)+1)*U:Nat)+1:ℝ)*
          (2:ℝ)^((K:ℝ)*CircuitBlocks.fee g.E (History.maximum g))) ∧
        NativeDfsControl.FileCall.Returns Z o
          (Fields.word (pair (pair (tally (d+1)) (tally (d+1))) u.compactSource))
          (Fields.word (encode (d+1) (packedFibreScalar u d))) t (H+max G (P+4096*U)) :=
  charged_padded_packed_scalar actual_padded_mode_raw_frame

#print axioms actual_charged_padded_packed_scalar
end SharpETH.Compact.ModeTraversal
