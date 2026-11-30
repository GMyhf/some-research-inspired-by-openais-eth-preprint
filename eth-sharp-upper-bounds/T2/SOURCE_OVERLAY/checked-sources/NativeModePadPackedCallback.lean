import NativeModePadScalar
import NativeModePhysicalPackedContraction

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsActive NativeDfsControl.Files NativeBinary PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata NativeSourceCount
open SharpETH.Compact.NeutralPadding
open scoped BigOperators Classical

/-- The retained depth determines both the precision and neutral padding.
It is not assumed equal to the residual query's variable count. -/
def DenotedMode.padInput (u : DenotedMode)
    (h : legal u.incidences u.buffer.val.K u.deg) (d : Nat) (hd : 0<d) :
    RetainedPrecisionInput :=
  ⟨u.countEnvironment h 0 0 d,hd,rfl⟩

def packedFibreScalar (u : DenotedMode) (d : Nat) : Coeff (d+1) :=
  ∑ i ∈ Finset.range (d+1),
    finiteReads (d+1) (d+1)
      (∑ S ∈ (eligible u.buffer.val.K : Finset (Finset (Incidence u.q))).filter
          (fun S => codeOf (physicalSlotOf u.base) u.buffer.val.K S = physicalMode u.buffer.val),
        physicalPackedWeight u d S) i

theorem packed_pad_source (u : DenotedMode)
    (h : legal u.incidences u.buffer.val.K u.deg) (d : Nat) (hd : 0<d) :
    (u.padInput h d hd).source = pair (pair (tally (d+1)) (tally (d+1))) u.compactSource :=
  exact_count_environment_input u h 0 0 d

theorem packed_pad_readout (u : DenotedMode)
    (h : legal u.incidences u.buffer.val.K u.deg) (d : Nat) (hd : 0<d) :
    (u.padInput h d hd).reply.output = encode (d+1) (packedFibreScalar u d) := by
  change encode (d+1) (∑ i ∈ Finset.range (d+1), finiteReads (d+1) (d+1)
    (localJob (u.countEnvironment h 0 0 d).graph
      (u.countEnvironment h 0 0 d).localEval).original i) = _
  rw [packed_mode_exact_contraction u h 0 0 d]
  rfl

/-- The legal packed callback, with before-input choice of ordinary
machine, retaining both the measured padded Jet cost and readout cost.
No lower bound on the count of original residual wires is assumed. -/
theorem charged_padded_packed_scalar
    (build : Computes RetainedPrecisionInput.source RetainedPrecisionInput.frame) :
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
          (Fields.word (encode (d+1) (packedFibreScalar u d))) t (H+max G (P+4096*U)) := by
  obtain ⟨Z,o,A,e,K,B,b,C,f,Q,r,run⟩ := measured_precision_scalar_of_compiler build
  refine ⟨Z,o,A,e,K,B,b,C,f,Q,r,?_⟩
  intro u h d k L hd
  dsimp only
  let a := u.padInput h d hd
  intro hs
  obtain ⟨t,ht,exec⟩ := run a k L hs
  refine ⟨t,ht,?_⟩
  change NativeDfsControl.FileCall.Returns Z o (Fields.word a.source)
    (Fields.word a.reply.output) t _ at exec
  rw [packed_pad_source u h d hd,packed_pad_readout u h d hd] at exec
  exact exec

#print axioms packed_pad_source
#print axioms packed_pad_readout
#print axioms charged_padded_packed_scalar
end SharpETH.Compact.ModeTraversal
