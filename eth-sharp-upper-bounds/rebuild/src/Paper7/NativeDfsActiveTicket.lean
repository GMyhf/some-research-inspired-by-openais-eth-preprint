import Paper7.NativeDfsActiveProbe
import Paper7.NativeDfsComparedFields
import Paper7.AlgebraShadowChart
/-! The saved creation descriptor is assembled even for an empty
packet set. A later query supplies its own actual packet and ports.
The beta bytes on this transition are exactly the cursor's issued
word, whose nominal precision is the child's original precision. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeGraphQuery
open NativeDfsBudget NativeDfsSchedule NativePackets ModeLabels SelectedRows
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

def Visit.menu (v:Visit):Type:=Original.Screened (symbols (labels v.q.s.tag) v.q.d) v.q.d.val (v.w-1) v.q.s.E

attribute [local irreducible] graphTag labels packets Scan.rowGroup Scan.colGroup
section Definition
attribute [local irreducible] Visit.menu
structure Ticket where
  visit:Visit
  positive:0<visit.w
  pick:visit.menu
end Definition

abbrev Ticket.q (z:Ticket):=z.visit.q
abbrev Ticket.w (z:Ticket):=z.visit.w
abbrev Ticket.arg (z:Ticket):=z.visit.arg
abbrev Ticket.S (z:Ticket):=symbols (labels z.q.s.tag) z.q.d
def Ticket.beta (z:Ticket):=Original.address z.S z.pick.val
def Ticket.address (z:Ticket):Word:=addressFile (labels z.q.s.tag) z.q.d z.beta z.w.size
def Ticket.file (z:Ticket):Word:=Files.pair z.visit.file z.address
def Ticket.header (z:Ticket):Fin 14→ℕ:=given z.q.s.E z.q.s.V z.q.s.H z.q.s.a z.w z.visit.ell z.arg.n z.q.d.val (z.w-1) 0 z.q.g.val z.q.at_.point.val.val 0 0
def Ticket.descriptor (z:Ticket):Word:=Files.pair (tuple z.header) (Files.pair z.q.z.geometry (z.arg.payload++z.address))
def Ticket.record (z:Ticket):Word:=true::Files.pair (tally z.w) z.descriptor

theorem Ticket.usable (z:Ticket):weight z.S z.beta<z.w:=by
  have h:SelectedRecurrence.weight z.S z.beta≤z.w-1:=by
    have eq:=Original.original_list z.S z.pick
    have score:=congrArg (cost (Rectangle.weights (packets z.q.s.tag*2^(z.q.d.val+1)) (z.w-1))) eq
    exact (Original.list_weight z.S z.beta).symm.le.trans (score.le.trans (Rectangle.feasible z.pick.val).2.2)
  have eq:weight z.S z.beta=SelectedRecurrence.weight z.S z.beta:=Finset.sum_comm
  exact eq.le.trans_lt (h.trans_lt (Nat.sub_lt (show 0<z.w from z.positive) (by decide)))

theorem Ticket.visitFile:Prints Ticket.file (Visit.file∘Ticket.visit):=(copy Ticket.file).first
theorem Ticket.parentField (i:Fin 9):Prints Ticket.file (fun z=>tally (z.q.z.fields i)):=
  Ticket.visitFile.then_ (Visit.parent_.reindex Ticket.visit) |>.then_ ((field i).reindex (fun z:Ticket=>z.q.z))
theorem Ticket.pointField (i:Fin 9):Prints Ticket.file (fun z=>tally (z.q.at_.sheet i)):=
  Ticket.visitFile.then_ (Visit.point_.reindex Ticket.visit) |>.then_ ((NodePoint.field i).reindex (fun z:Ticket=>z.q.at_))

theorem Ticket.widthMinus:Prints Ticket.file (fun z=>tally (z.w-1)):=by
  let n:=fun z:Ticket=>z.w-1
  have eq:∀z:Ticket,z.w=n z+1:=by intro z;exact (Nat.sub_add_cancel (show 1≤z.w from z.positive)).symm
  exact ((Ticket.pointField 7).congr (fun z=>congrArg tally (eq z))).then_ (predecessor n)

theorem Ticket.headerField (i:Fin 14):Prints Ticket.file (fun z=>tally (z.header i)):=by
  fin_cases i
  · exact Ticket.parentField 0
  · exact Ticket.parentField 1
  · exact Ticket.parentField 2
  · exact Ticket.pointField 1
  · exact Ticket.pointField 7
  · exact Ticket.parentField 7
  · exact Ticket.visitFile.then_ (Visit.modDegree.reindex Ticket.visit)
  · exact Ticket.pointField 3
  · exact Ticket.widthMinus
  · exact constant Ticket.file []
  · exact (copy Ticket.file).first.first.second
  · exact (copy Ticket.file).first.first.first.second
  · exact constant Ticket.file []
  · exact constant Ticket.file []

theorem Ticket.printed:Prints Ticket.file Ticket.descriptor:=by
  have h:=tuple_written Ticket.file Ticket.header Ticket.headerField
  have parent:=Ticket.visitFile.then_ (Visit.parent_.reindex Ticket.visit)
  have src:=Ticket.visitFile.then_ (Visit.payload.reindex Ticket.visit)
  exact h.both (parent.second.first.both (src.append (copy Ticket.file).second))

theorem Ticket.stored:Prints Ticket.file Ticket.record:=((Ticket.pointField 7).both Ticket.printed).tag true

end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Ticket.stored
