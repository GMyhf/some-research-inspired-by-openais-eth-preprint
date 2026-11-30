import Paper7.PermissionRightDeclaredFile
import Paper7.PermissionRightIndexedReading
import Paper7.PermissionFixedNamedBridge

/-! One forward ordinary machine emits the honest filled host and every
endpoint. One ordinary reader recovers even the full all-free count
from the associated singleton or whole-probe word. -/
namespace Paper7.PermissionRightDeclaredReduction
open PermissionRightDeclaredFile PermissionRightDeclaredFile.Instance PermissionFixedPhysicalMap
open DefinitionalCNF CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
noncomputable section
abbrev G (I:Instance):=PermissionRightDeclaredNames.target I.f
def host (I:Instance):Input:=Fields.word (PermissionRightHostFile.file (G I))
theorem last:Computed (fun I=>Fields.word I.bytes) host:=by
  obtain ⟨D,o,f,C,e,all_,run_⟩:=PermissionRightHostFile.ordinary
  apply from_total _ _ D o f C e all_ ?_
  intro I;have used:=PermissionRightDeclaredNames.occupied I.f
  have answer:=run_ _ (G I) (PermissionFixedNamedBridge.Instance.fits _ used) used (PermissionRightDeclaredNames.three I.f I.arity)
  rw [←Fields.word_bits (f (Fields.word I.bytes))];exact congrArg Fields.word answer
theorem front:Computed explicitSource host ∧ Computed (fun J:{I:Instance//I.Bounded}=>J.val.source) (fun J=>host J.val):=by
  refine ⟨compose PermissionRightDeclaredFile.charged last,compose PermissionRightDeclaredFile.bare ?_⟩
  obtain ⟨M,o,C,e,run_⟩:=last;exact ⟨M,o,C,e,fun J=>run_ J.val⟩
theorem readback:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(I:Instance) (full:Bool) (rank p H dt:ℕ),let g:=G I
      let q:=PermissionRightIndexedReading.precision g p H dt;let value:=PermissionRightIndexedReading.value g full rank p H dt
      Fields.bits (f (PermissionRightFile.input (PermissionRightIndexedReading.exponent g) q
        (PermissionRightIndexedReading.shift g full) I.vars value))=BitStream.low (I.vars+1) (Nat.card {x//Holds I.f x}) []:=by
  obtain ⟨D,o,f,C,e,all_,reads⟩:=PermissionRightOriginal.ordinary
  refine ⟨D,o,f,C,e,all_,?_⟩;intro I full rank p H dt
  have z:=PermissionRightIndexedReading.original (G I) f reads (PermissionRightDeclaredNames.occupied I.f) full rank p H dt I.vars le_rfl
  exact z.trans (congrArg (fun N=>BitStream.low (I.vars+1) N []) (PermissionRightDeclaredNames.count I.f))
#print axioms front
#print axioms readback
end
end Paper7.PermissionRightDeclaredReduction

