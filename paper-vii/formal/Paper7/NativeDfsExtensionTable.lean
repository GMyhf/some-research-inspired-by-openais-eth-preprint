import Paper7.NativeDfsExtensionController
import Paper7.NativeDfsExtensionAddress
import Paper7.NativeDfsExtensionGroup
import Paper7.NativeDfsExtensionPoint
/-! This finite instruction and return table dispatches the chosen field's
actual stages at the original physical opcodes. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open NativeDfsActive.Control (Operation)
def meshOp : Operation := ⟨Sweep,Sweep.source,Sweep.event,Sweep.action.computes⟩
def probeOp : Operation := ⟨Counter,Counter.source,Counter.event,Counter.action.computes⟩
def cursorOp : Operation := ⟨Cursor,Cursor.source,Cursor.event,Cursor.action.computes⟩
def groupOp : Operation := ⟨Group,Group.source,Group.event,Group.action.computes⟩
def addressOp : Operation := ⟨Address,Address.source,Address.event,Address.action.computes⟩
def probeReplyOp : Operation := ⟨ProbeReply,ProbeReply.source,ProbeReply.event,ProbeReply.action.computes⟩
def pointReplyOp : Operation := ⟨Point,Point.source,Point.event,Point.action.computes⟩
def endOp : Operation := ⟨Recovery,endSource,fun r=>.complete r.problem.output,end_action⟩
def program : Controller.Table :=
  ⟨![meshOp,meshOp,probeOp,cursorOp,groupOp,addressOp,probeReplyOp,pointReplyOp,endOp],
    Answer,Answer.body,Answer.event,Answer.action.computes⟩
end Paper7.NativeDfsExtension.Physical
