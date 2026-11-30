import Paper7.PermissionGeneralPhaseRun
import Paper7.PermissionRightDeclaredFile
import Paper7.PermissionRightIndexedReading
import Paper7.PermissionFixedNamedBridge

/-! Complete strict-degree-three native U1 front and reply for every
explicit three-width original CNF, with all of its declared variables. -/
namespace Paper7.PermissionGeneralPhaseFile
open DefinitionalCNF PermissionRightDeclaredFile PermissionRightDeclaredFile.Instance PermissionFixedPhysicalMap
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Relativized Counter
noncomputable section
def core (I:Instance):=PermissionFixedPhaseCloning.formula I.f
def bytes (I:Instance):=PermissionIndexedFile.write (core I)
def host (I:Instance):=Fields.word (PermissionRightHostFile.file (core I))
theorem charged:Computed explicitSource (fun I=>Fields.word (bytes I)):=by
  obtain ⟨D,o,f,C,e,all_,run_⟩:=NativePhysicalSlots.dynamic_file PermissionGeneralPhaseRun.program (by decide:4≤252)
  apply from_total _ _ D o f C e all_ ?_;intro I
  obtain ⟨head,data⟩:=PermissionGeneralPhaseRun.computed I.f I.arity
  have word:Fields.bits (f I.explicitSource)=bytes I:=(run_ _ _ _ head).trans data
  rw [←Fields.word_bits (f I.explicitSource),word]
theorem bare:Computed (fun I:{J:Instance//J.Bounded}=>I.val.source) (fun I=>Fields.word (bytes I.val)):=by
  let L:=PermissionBareHeader.lengthTerm;let keep:=PermissionGeneralPhaseRun.limit_ L L
  obtain ⟨D,o,f,C,e,all_,read⟩:=PermissionBareHeader.binary_file PermissionGeneralPhaseRun.program L keep
  have found (J:{I:Instance//I.Bounded}):∃tail,Fields.bits (f J.val.source)=Tagged.pairWord (bytes J.val) tail:=by
    let I:=J.val;let v:Fin 1→ℕ:=fun _=>(PermissionIndexedFile.write I.f).length
    have bounded:I.vars≤(PermissionIndexedFile.write I.f).length:=J.property
    have got:=read I.vars I.f bounded (PermissionBareHeader.limits I.f).2
    obtain ⟨head,data⟩:=PermissionGeneralPhaseRun.computed I.f I.arity
    have room:2*(bytes I).length+1≤keep.eval v:=by
      rw [show keep.eval v=PermissionGeneralPhaseRun.bound (PermissionIndexedFile.write I.f).length (PermissionIndexedFile.write I.f).length from PermissionGeneralPhaseRun.lim_value L L v]
      exact (PermissionGeneralPhaseRun.space I.f).trans (PermissionGeneralPhaseRun.bound_mono bounded)
    obtain ⟨tail,hit⟩:=PermissionRightDeclaredWindow.capture _ (bytes I) (keep.eval v) head data room
    exact ⟨tail,got.trans hit⟩
  choose tail eq using found
  apply compose _ (projection (fun J:{I:Instance//I.Bounded}=>bytes J.val) tail)
  apply from_total _ _ D o f C e all_ ?_;intro J;rw [←Fields.word_bits (f J.val.source),eq]
theorem last:Computed (fun I=>Fields.word (bytes I)) host:=by
  obtain ⟨D,o,f,C,e,all_,run_⟩:=PermissionRightHostFile.ordinary
  apply from_total _ _ D o f C e all_ ?_;intro I
  have used:=PermissionFixedPhaseDegree.used I.f
  have answer:=run_ _ (core I) (PermissionFixedNamedBridge.Instance.fits _ used) used (PermissionFixedPhaseDegree.three I.f I.arity)
  rw [←Fields.word_bits (f (Fields.word (bytes I)))];exact congrArg Fields.word answer
theorem forward:Computed explicitSource host ∧ Computed (fun J:{I:Instance//I.Bounded}=>J.val.source) (fun J=>host J.val):=by
  refine ⟨compose charged last,compose bare ?_⟩
  obtain ⟨M,o,C,e,run_⟩:=last;exact ⟨M,o,C,e,fun J=>run_ J.val⟩
theorem readback:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(I:Instance) (full:Bool) (rank p H dt:ℕ),let g:=core I
      let q:=PermissionRightIndexedReading.precision g p H dt;let value:=PermissionRightIndexedReading.value g full rank p H dt
      Fields.bits (f (PermissionRightFile.input (PermissionRightIndexedReading.exponent g) q
        (PermissionRightIndexedReading.shift g full) I.vars value))=BitStream.low (I.vars+1) (Nat.card {x//Holds I.f x}) []:=by
  obtain ⟨D,o,f,C,e,all_,reads⟩:=PermissionRightOriginal.ordinary
  refine ⟨D,o,f,C,e,all_,?_⟩;intro I full rank p H dt
  have z:=PermissionRightIndexedReading.original (core I) f reads (PermissionFixedPhaseDegree.used I.f) full rank p H dt I.vars
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact z.trans (congrArg (fun N=>BitStream.low (I.vars+1) N []) (PermissionFixedPhaseCloning.count_ I.f))
#print axioms forward
#print axioms readback
end
end Paper7.PermissionGeneralPhaseFile

