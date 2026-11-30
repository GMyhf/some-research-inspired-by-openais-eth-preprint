import T2LeftNeutralPadRetained
import T2ModeMachineOneScalar

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files NativeDfsActive NativeBinary
open NativeDfsActive.History (maximum declarationSize)
open PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata
open SharpETH.Compact.ModeTraversal.CoeffSum
open scoped BigOperators

def RetainedPrecisionInput.reply (u : RetainedPrecisionInput) : ReturnInput :=
  ⟨⟨u.a.p,u.a.d+1,Nat.succ_pos _,finiteReads u.a.p (u.a.d+1)
    (localJob u.a.graph u.a.localEval).original⟩,u.a.modeSource⟩

/-- Same-run scalar output after compiling and executing the retained-width
padded D1 input. The readout steps and previous head radius are both
charged on this same ordinary machine. -/
theorem measured_precision_scalar_of_compiler
    (build : Computes RetainedPrecisionInput.source RetainedPrecisionInput.frame) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b C d Q r : Nat,
      ∀ (u : RetainedPrecisionInput) (k L : Nat), SourceSyntax u.a k L →
      let g := u.run.padded.graph
      let P := A*(g.E+g.ell+declarationSize g+1)^e
      let U := B*(NativeVertexCall.inputCap g+1)^b
      let G := C*(u.source.length+1)^d
      let H := Q*(u.source.length+u.reply.word.length+1)^r
      ∃ t : Nat,
        (t:ℝ) ≤ H+((G:ℝ)+1+(P:ℝ)*(((2^(max (L*k) 1)+1)*U:Nat)+1:ℝ)*
          (2:ℝ)^((K:ℝ)*CircuitBlocks.fee g.E (maximum g))) ∧
        NativeDfsControl.FileCall.Returns Z o (Fields.word u.source)
          (Fields.word (encode u.a.p (∑ i ∈ Finset.range (u.a.d+1),
            finiteReads u.a.p (u.a.d+1) (localJob u.a.graph u.a.localEval).original i))) t
          (H+max G (P+4096*U)) := by
  obtain ⟨D,o,A,e,K,B,b,C,d,run⟩ := measured_precision_mode_of_compiler build
  obtain ⟨Z,z,Q,r,read⟩ := measured_jet_scalar D o
  refine ⟨Z,z,A,e,K,B,b,C,d,Q,r,?_⟩
  intro u k L h
  dsimp only
  obtain ⟨t,ht,ret⟩ := run u k L h
  obtain ⟨w,hw,record⟩ := read u.reply t _ ret
  refine ⟨w,?_,record⟩
  have hw' : (w:ℝ)≤(Q*(u.reply.source.length+u.reply.word.length+1)^r : Nat)+t := by
    exact_mod_cast hw
  have iface : u.reply.source=u.source := rfl
  rw [iface] at hw'
  exact hw'.trans (add_le_add_left ht _)

#print axioms measured_precision_scalar_of_compiler
end SharpETH.Compact.NeutralPadding
