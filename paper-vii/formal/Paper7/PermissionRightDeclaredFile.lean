import Paper7.PermissionRightDeclaredRun
import Paper7.PermissionRightDeclaredWindow
import Paper7.NativePhysicalDynamicFile

/-! The machine can start from the bare canonical index file when its
declared namespace is input-bounded, or from fully charged unary
dimensions and the unchanged canonical payload for an arbitrary namespace. -/
namespace Paper7.PermissionRightDeclaredFile
open DefinitionalCNF PermissionIndexedFile PermissionFixedPhysicalMap PermissionRightDeclaredRun
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Relativized Counter
structure Instance where
  vars:ℕ
  f:CNF (Fin vars)
  arity:∀C∈f,C.length≤3
namespace Instance
def source (I:Instance):Input:=Fields.word (write I.f)
def explicitSource (I:Instance):Input:=RawFamily.binarySource (by decide:4≤252) (PermissionBareHeader.dims I.f) (write I.f)
noncomputable def bytes (I:Instance):=write (PermissionRightDeclaredNames.target I.f)
def Bounded (I:Instance):Prop:=I.vars≤(write I.f).length
end Instance
open Instance
noncomputable section
theorem charged:Computed explicitSource (fun I=>Fields.word I.bytes):=by
  obtain ⟨D,o,f,C,e,all_,run_⟩:=NativePhysicalSlots.dynamic_file program (by decide:4≤252)
  apply from_total _ _ D o f C e all_ ?_;intro I
  obtain ⟨head,data⟩:=computed I.f I.arity
  have word:Fields.bits (f I.explicitSource)=I.bytes:=(run_ _ _ _ head).trans data
  rw [←Fields.word_bits (f I.explicitSource),word]

theorem bare:Computed (fun I:{J:Instance//J.Bounded}=>I.val.source) (fun I=>Fields.word I.val.bytes):=by
  let L:=PermissionBareHeader.lengthTerm
  let keep:=limit_ L L
  obtain ⟨D,o,f,C,e,all_,read⟩:=PermissionBareHeader.binary_file program L keep
  have found (J:{I:Instance//I.Bounded}):∃tail,Fields.bits (f J.val.source)=Tagged.pairWord J.val.bytes tail:=by
    let I:=J.val;let v:Fin 1→ℕ:=fun _=>(write I.f).length
    have bounded:I.vars≤(write I.f).length:=J.property
    have bytes:=read I.vars I.f bounded (PermissionBareHeader.limits I.f).2
    obtain ⟨head,data⟩:=computed I.f I.arity
    have room:2*I.bytes.length+1≤keep.eval v:=by
      have cap:=space I.f I.arity
      rw [show keep.eval v=bound (write I.f).length (write I.f).length from limit_value L L v]
      apply le_trans cap
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left bounded _) 1) (Nat.add_le_add_right (Nat.add_le_add_left bounded _) 1))
    obtain ⟨tail,hit⟩:=PermissionRightDeclaredWindow.capture _ I.bytes (keep.eval v) head data room
    exact ⟨tail,bytes.trans hit⟩
  choose tail eq using found
  apply compose _ (projection (fun J:{I:Instance//I.Bounded}=>J.val.bytes) tail)
  apply from_total _ _ D o f C e all_ ?_;intro J
  rw [←Fields.word_bits (f J.val.source),eq]
#print axioms charged
#print axioms bare
end
end Paper7.PermissionRightDeclaredFile

