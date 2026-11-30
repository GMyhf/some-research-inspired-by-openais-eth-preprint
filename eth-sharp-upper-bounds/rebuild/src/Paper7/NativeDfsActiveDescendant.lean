import Paper7.NativeDfsActiveTicket
import Paper7.NativeDfsNumberedField
import Paper7.NativeDfsTupleNine
import Paper7.NativeDfsArchiveAppend
/-! The physical descent frame retains the new geometry and links,
one fresh immutable creation record, and the child's actual nominal
precision. A parent's complete live stack is never copied into the
new creation record. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.PacketPorts
open NativeDfsNetwork.Directory.Creation NativePhysicalSlots.Packing NativeDfsSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

attribute [local irreducible] NativeGraphLabels.graphTag NativePhysicalSlots.Packing.packets NativePhysicalSlots.Packing.labels
attribute [local irreducible] Group.geometry Group.origins Ticket.descriptor Ticket.record

structure Node where
  graph:BareGraph.Data
  scale:ℕ
  delta:ℕ
  depth:ℕ
  p:ℕ
  ell:ℕ
  B:ℕ
  origin:ℕ→Origin
  book:Word

def Node.fields (n:Node):Fin 9→ℕ:=![n.graph.E,n.graph.V,n.graph.H,n.scale,n.delta,n.depth,n.p,n.ell,n.B]
def Node.dir (n:Node):Word:=savedFile n.B (n.graph.V+n.graph.H) n.origin
def Node.file (n:Node):Word:=Files.pair (tuple n.fields) (Files.pair n.graph.raw (Files.pair n.dir n.book))

def Parent.node (p:Parent):Node:=
  let s:=p.site
  ⟨⟨s.E,s.V,s.H,s.a,s.x,s.y,s.Y,s.X⟩,s.scale,s.delta,s.depth,p.p,p.ell,p.B,p.origins,p.book⟩

theorem Parent.node_file (p:Parent):p.node.file=p.file:=rfl

def Ticket.key (z:Ticket):Word:=CircuitEncoding.Code.field z.q.z.B (z.q.s.depth+1)
def Ticket.archive (z:Ticket):Word:=z.q.z.book++Archive.stamp z.key z.record
def Ticket.next (z:Ticket):Node:=
  ⟨z.q.geometry,z.q.s.scale,z.q.s.delta,z.q.s.depth+1,z.w,z.visit.ell,z.q.z.B,z.q.origins,z.archive⟩

theorem Ticket.archiveKey:Prints Ticket.file Ticket.key:=
  binaryId Ticket.file (fun z=>z.q.z.B) (fun z=>z.q.s.depth+1) (Ticket.parentField 8) (Ticket.parentField 5).successor
    (fun z=>z.q.depth_)
theorem Ticket.parent_:Prints Ticket.file (fun z=>z.q.z.file):=Ticket.visitFile.then_ (Visit.parent_.reindex Ticket.visit)
theorem Ticket.group_:Prints Ticket.file (fun z=>z.q.file):=(copy Ticket.file).first.first

theorem Ticket.savedArchive:Prints Ticket.file Ticket.archive:=
  Ticket.parent_.second.second.second.append ((Ticket.archiveKey.both Ticket.stored).then_ (Archive.annotated Ticket.key Ticket.record))

theorem Ticket.geometryField (j:Fin 4):Prints Ticket.file (fun z=>tally (z.q.geometry.dims j)):=
  Ticket.group_.then_ ((Group.dimension j).reindex Ticket.q)

theorem Ticket.nextHeader:Prints Ticket.file (fun z=>tuple z.next.fields):=
  tupleNine Ticket.file (fun z=>z.q.geometry.E) (fun z=>z.q.geometry.V) (fun z=>z.q.geometry.H)
    (fun z=>z.q.s.scale) (fun z=>z.q.s.delta) (fun z=>z.q.s.depth+1) Ticket.w (fun z=>z.visit.ell) (fun z=>z.q.z.B)
    (Ticket.geometryField 0) (Ticket.geometryField 1) (Ticket.geometryField 2)
    (Ticket.parentField 3) (Ticket.parentField 4) (Ticket.parentField 5).successor (Ticket.pointField 7) (Ticket.parentField 7) (Ticket.parentField 8)

theorem Ticket.nextField (i:Fin 9):Prints Ticket.file (fun z=>tally (z.next.fields i)):=
  Ticket.nextHeader.then_ (tuple_field (fun z:Ticket=>z.next.fields) i)

theorem Ticket.descend:Prints Ticket.file (Node.file∘Ticket.next):=by
  have dims:=Ticket.nextHeader
  have geom:=Ticket.group_.then_ (Group.sourceBytes.reindex Ticket.q)
  have refs:=Ticket.group_.then_ (Group.saved.reindex Ticket.q)
  exact dims.both (geom.both (refs.both Ticket.savedArchive))

theorem Ticket.nominal (z:Ticket):z.next.p=z.q.z.p+NativeBudget.extra z.q.s.E z.q.at_.point:=rfl
theorem Ticket.history (z:Ticket) (old:List (Archive.Frame z.q.z.B)) (kept:z.q.z.book=Archive.book old):
    z.next.book=Archive.book (old++[(FiniteThreshold.digits z.q.z.B (z.q.s.depth+1),z.record)]):=by
  change z.q.z.book++Archive.stamp z.key z.record=_
  rw [kept];simp only [Archive.book,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl

end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Ticket.descend
