import Paper7.NormalBarrierTracePhysicalWordSize
import Paper7.NativeValueCNFCompactWords
import Paper7.NativeValueProbeSlots
import Paper7.NativeValueCountAddresses
import Paper7.AlgebraPermissionExposedParameterField

/-! Serialize the actual fixed-width little-endian answer of the
physical decoder using the ordinary self-delimiting binary count field.
The only unary counter is its number of significant bits. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountFields
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeValueOracle NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding.Code MainUniform Numbers
attribute [local irreducible] Prints Computes

def digits (w x:ℕ):Fin w→Bool:=fun j=>x.testBit j.val

theorem canonical {α:Type} (w v:α→ℕ) (pos:∀a,0<w a) (fit:∀a,v a<2^w a):
    Prints (fun a=>List.ofFn (digits (w a) (v a))) (fun a=>Fields.natField (v a)):=by
  let s:=fun a=>List.ofFn (digits (w a) (v a))
  have little:Prints s (fun a=>MaskFile.mask (w a) (v a)):=
    (copy s).congr (fun a=>(low_digits (w a) (v a)).symm)
  have big:Prints s (fun a=>field (w a) (v a)):=
    (CircuitBlocks.Boundary.Deployment.reverse_file.reindex s).congr (by
      intro a
      rw [PermissionExposedParameterField.field_reverse _ _ (fit a),low_digits]
      rfl)
  have sizes:=NormalBarrier.BinaryModulus.Physical.FieldSize.significant s w v fit little
  have logical (n:ℕ):Fields.width n=if n.size=0 then 1 else n.size:=by
    by_cases h:n=0
    · subst n
      simp [Fields.width]
    · have nz:0<n.size:=Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
      rw [if_neg (Nat.ne_of_gt nz),ProbeSlots.size_eq,field_width _ h]
  have width:Prints s (fun a=>tally (Fields.width (v a))):=by
    apply (sizes.ifEmpty (constant s (tally 1)) sizes).congr
    intro a
    rw [logical]
    simp only [tally,List.length_replicate]
    split <;> rfl
  have whole:N s w:=(copy s).length_.computes.congr (fun a=>congrArg tally (List.length_ofFn (f:=digits (w a) (v a))))
  have enough (a:α):Fields.width (v a)≤w a:=by
    rw [logical]
    split <;> first | exact pos a | exact Nat.size_le.mpr (fit a)
  have reduced:=CNFPad.shrink enough (fun a=>Fields.width_pos (v a)) width.computes whole big
  exact (width.append (constant s [false])).append reduced

#print axioms canonical
end Paper7.OrdinaryMenuPublic.CountFields
