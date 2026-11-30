import Paper7.NativeDfsHermiteFrame
import Paper7.NativeDfsAddressSumFrame
import Paper7.NativeDfsFiniteDispatch
/-! The finite instruction table of the contraction's active frame
controller. Each ordinary routine produces the actual stack event.
All heterogeneous file formats are kept in the specification; the
physical dispatch input is only the unary opcode and its bytes. -/
noncomputable section
namespace Paper7.NativeDfsActive.Control
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Operation where
  Arg:Type
  src:Arg→Word
  event:Arg→Event
  run:Computes src (Event.code∘event)

def meshOp:Operation:=⟨Sweep,Sweep.source,Sweep.out,Sweep.step.computes⟩
def probeOp:Operation:=⟨ProbeCounter,ProbeCounter.source,ProbeCounter.out,ProbeCounter.step.computes⟩
def cursorOp:Operation:=⟨CursorState,CursorState.source,CursorState.out,CursorState.step.computes⟩
def groupOp:Operation:=⟨GroupState,GroupState.source,GroupState.event,GroupState.issued.computes⟩
def addressOp:Operation:=⟨AddressReply,AddressReply.source,fun s=>.advance (wrap .cursor s.next.source),AddressReply.added.computes⟩
def probeReplyOp:Operation:=⟨ProbeReply,ProbeReply.source,fun r=>.advance (wrap .probe r.next.source),ProbeReply.appended.computes⟩
def pointReplyOp:Operation:=⟨PointReply,PointReply.source,fun r=>.advance (wrap .mesh r.next.source),PointReply.collected.computes⟩
def recoverOp:Operation:=⟨Recovery.Completed,Recovery.Completed.source,fun r=>.complete r.problem.output,Recovery.collected⟩
def operations:Fin 9→Operation:=![meshOp,meshOp,probeOp,cursorOp,groupOp,addressOp,probeReplyOp,pointReplyOp,recoverOp]

def resumeBody (r:GroupReply):Word:=Files.pair r.frame.source (r.data.word r.y)
theorem resumed:Computes resumeBody (fun r=>r.out.code):=
  (((copy resumeBody).tag true).then_ GroupReply.resumed).computes

inductive Transfer (node:Routine):Word→Event→ℕ→ℕ→Prop
  | nodeCall (x:Word) (e:Event) (t W:ℕ) (call:node.takes x e.code t W):Transfer node (wrap .node x) e t W
  | stage (j:Fin 9) (x:(operations j).Arg):Transfer node
      (false::(Fields.unary j.succ.val++(operations j).src x)) ((operations j).event x) 0 0
  | returned (r:GroupReply):Transfer node r.source r.out 0 0

end Paper7.NativeDfsActive.Control
#print axioms Paper7.NativeDfsActive.Control.operations
