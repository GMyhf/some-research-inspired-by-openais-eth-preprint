import Paper7.NativeDfsExtensionLiveSize
import Paper7.NativeDfsExtensionTable
import Paper7.NativeDfsExtensionStack
/-! The finitely many physically emitted instructions have one uniform
source/event byte and local execution bound at every reached mesh state. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Space
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive (wrap)
open NativeDfsActive.Storage (Small)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Contour Physical
attribute [local irreducible] NativeDfsActive.Storage.Small NativeDfsOrigin.Table.recordFile
set_option maxHeartbeats 180000
attribute [local irreducible] NativeDfsActive.Parent.file NativeDfsActive.Parent.rooted NativeDfsActive.NodePoint.file NativeDfsActive.NodePoint.bank NativeDfsExtension.data NativeDfsExtension.samples NativeDfsExtension.sample NativeDfsExtension.probeValue NativeDfsExtension.Contour.VisitPlan.acc NativeDfsActive.Control.prefixValue
structure Form where
  Arg:Type
  base:Arg→ℕ
  src:Arg→Word
  out:Arg→Event
  short:Small base (fun p=>(src p).length)
  step (node:Routine) (p:Arg):Controller.Transfer program node (src p) (out p) 0 0

def sweepForm:Form:=⟨Part,Part.root,fun p=>wrap .mesh p.current.source,fun p=>p.current.event,sweep_size.wrapped_ _,
  fun node p=>Controller.Transfer.stage (v:=program) (node:=node) (0:Fin 9) p.current⟩
def finalForm:Form:=⟨Part,Part.root,fun p=>wrap .meshDone (endSource (p.z.finished (p.done_.flatMap (p.z.entries p.vs)))),
  fun p=>.complete (p.z.finished (p.done_.flatMap (p.z.entries p.vs))).problem.output,recovery_size.wrapped_ _,
  fun node p=>Controller.Transfer.stage (v:=program) (node:=node) (8:Fin 9) (p.z.finished (p.done_.flatMap (p.z.entries p.vs)))⟩
def pointForm:Form:=⟨Mark,Mark.root,fun p=>wrap .pointDone p.return_.source,fun p=>p.return_.event,
  point_reply_size.wrapped_ _,fun node p=>Controller.Transfer.stage (v:=program) (node:=node) (7:Fin 9) p.return_⟩
def probeForm:Form:=⟨ProbeAt,ProbeAt.root,fun p=>wrap .probe p.frame.source,fun p=>p.frame.event,ProbeAt.parts.1.wrapped_ _,
  fun node p=>Controller.Transfer.stage (v:=program) (node:=node) (2:Fin 9) p.frame⟩
def probeBackForm:Form:=⟨CursorAt,CursorAt.root,fun p=>wrap .probeDone p.back.source,fun p=>p.back.event,
  CursorAt.back_size.wrapped_ _,fun node p=>Controller.Transfer.stage (v:=program) (node:=node) (6:Fin 9) p.back⟩
attribute [local irreducible] Physical.Cursor.source Physical.Cursor.event Physical.Cursor.pending Physical.Group.source Physical.Group.event
private theorem cursor_rule (node:Routine) (r:Physical.Cursor):Controller.Transfer program node (wrap .cursor r.source) r.event 0 0:=
  Controller.Transfer.stage (v:=program) (node:=node) (3:Fin 9) r

def cursorForm:Form:=⟨CursorAt,CursorAt.root,fun p=>wrap .cursor p.frame.source,fun p=>p.frame.event,(CursorAt.parts.1.wrapped_ (a:=fun r:CursorAt=>r.frame.source) .cursor),
  fun node p=>cursor_rule node p.frame⟩
def groupForm:Form:=⟨GroupAt,GroupAt.root,fun p=>wrap .group p.frame.source,fun p=>p.frame.event,GroupAt.parts.1.wrapped_ _,
  fun node p=>Controller.Transfer.stage (v:=program) (node:=node) (4:Fin 9) p.frame⟩
def groupBackForm:Form:=⟨GroupAt,GroupAt.root,fun p=>replySource p.return_,fun p=>p.return_.event,GroupAt.parts.2.1,
  fun node p=>Controller.Transfer.returned (v:=program) (node:=node) p.return_⟩
def sumForm:Form:=⟨GroupAt,GroupAt.root,fun p=>wrap .addressDone p.done_.source,fun p=>p.done_.event,
  GroupAt.parts.2.2.wrapped_ _,fun node p=>Controller.Transfer.stage (v:=program) (node:=node) (5:Fin 9) p.done_⟩
def form:Fin 9→Form:=![sweepForm,finalForm,pointForm,probeForm,probeBackForm,cursorForm,groupForm,groupBackForm,sumForm]

end Paper7.NativeDfsExtension.Space
