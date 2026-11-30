import Paper7.NativeDfsActiveFrame
/-! Every point, its nominal precision, the number of probes and
the initial address cursor are measured from the very same saved
parent frame and the current real mesh-list record. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsSchedule NativeDfsNetwork.PacketPorts
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem NodePoint.requested:Prints NodePoint.file (fun z=>Fields.bits (z.parent.raw z.point.val.val z.parent.p)):=by
  let get:Prints NodePoint.file (Parent.file∘NodePoint.parent):=(copy NodePoint.file).first
  exact request NodePoint.file NodePoint.parent (fun z=>z.point.val.val) (fun z=>z.parent.p) get (copy NodePoint.file).second
    (get.then_ ((field 6).reindex NodePoint.parent))

theorem NodePoint.summary:Prints NodePoint.file (fun z=>Fields.bits (RawFamily.binarySource (by decide:9≤252) z.sheet [])):=by
  obtain ⟨D,o,F,C,e,clk,out⟩:=Point.file
  apply NodePoint.requested.raw clk;intro z
  let a:=z.parent;let s:=a.site
  have got:=out (a.params z.point.val.val a.p) a.geometry s.pos (consistent a) s.active
    (show 0<(s.scale/s.delta).log2 by have:=s.large;omega) z.point rfl
  exact congrArg Fields.bits got

theorem NodePoint.field (i:Fin 9):Prints NodePoint.file (fun z=>tally (z.sheet i)):=
  NodePoint.summary.then_ (raw_field NodePoint.sheet (fun _=>[]) (by decide:9≤252) i)

theorem NodePoint.cursor:Prints NodePoint.file (fun z=>(NativeDfsBudget.Masked.Runtime.Cursor.Visit.mk z.bank 0).source):=by
  obtain ⟨D,o,F,C,e,clk,out⟩:=Point.Cursor.original
  apply NodePoint.requested.raw clk;intro z
  let a:=z.parent;let s:=a.site
  have got:=out s.E s.V s.H s.scale s.delta s.depth a.p s.x s.y s.Y s.X z.point s.pos s.large s.active s.left s.right
  exact congrArg Fields.bits got

def NodePoint.initial (z:NodePoint):Word:=
  let v:=NativeDfsBudget.Masked.Runtime.Cursor.Visit.mk z.bank 0
  Files.pair z.file (Files.pair (tuple z.sheet) v.source)

theorem NodePoint.installed:Prints NodePoint.file NodePoint.initial:=
  (copy NodePoint.file).both ((tuple_written NodePoint.file NodePoint.sheet NodePoint.field).both NodePoint.cursor)

end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.NodePoint.installed
