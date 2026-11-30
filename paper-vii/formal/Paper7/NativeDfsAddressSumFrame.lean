import Paper7.NativeDfsCursorFrameStep
/-! Complete one issued address by adding its group product to the
saved probe sum. The next cursor bank is the one saved before the
first descent, independent of the histories of the 64 children. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

section Record
attribute [local irreducible] NodePoint.algebra
structure AddressReply where
  cursor:CursorState
  value:cursor.v.algebra
end Record

attribute [local irreducible] PermissionModulusLift.lifted NodePoint.bank

def AddressReply.source (s:AddressReply):Word:=
  let r:=s.cursor
  Files.pair (r.v.word s.value) (Files.pair r.dims r.pending)
def AddressReply.next (s:AddressReply):CursorState:=
  let r:=s.cursor
  let y:=NativeDfsGroup.combine false (show Element r.v.q.s.scale r.v.w r.v.ell from r.sum)
    (show Element r.v.q.s.scale r.v.w r.v.ell from s.value)
  {r with index:=r.index+1,sum:=y}

theorem AddressReply.added:Prints AddressReply.source (fun z=>(Event.advance (wrap .cursor z.next.source)).code):=by
  have src:=copy AddressReply.source
  have pend:=src.second.second
  have point:Prints AddressReply.source (fun s=>s.cursor.v.point.file):=pend.first.first.first
  have head_:=point.then_ (NodePoint.ringHead.reindex (fun s:AddressReply=>s.cursor.v.point))
  have result:=computed false (fun s:AddressReply=>s.cursor.v.q.s.scale) (fun s=>s.cursor.v.w) (fun s=>s.cursor.v.ell)
    (fun s=>s.cursor.sum) (fun s=>s.value) head_ pend.second.second.first src.first
  exact advance .cursor (pend.first.both (pend.second.first.both (result.both (src.second.first.both pend.second.second.second))))

theorem CursorState.ticket (r:CursorState) (pos:0<r.v.w) (hit:r.c.yielded=true):
    ∃z:Ticket,z.visit=r.v ∧ z.file=Files.pair r.v.file r.c.words:=by
  obtain ⟨z,zv,zw⟩:=Ticket.issued r.v pos r.index hit
  exact ⟨z,zv,by rw [Ticket.file,zv,zw];rfl⟩

theorem CursorState.issue_event (r:CursorState) (pos:0<r.v.w) (hit:r.c.yielded=true):
    ∃g:GroupState,g.z.visit=r.v ∧ g.z.file=Files.pair r.v.file r.c.words ∧ g.source=r.group:=by
  obtain ⟨z,zv,src⟩:=r.ticket pos hit
  let g:GroupState:=⟨z,(1:Element z.q.s.scale z.w z.visit.ell),r.pending⟩
  refine ⟨g,zv,src,?_⟩
  change Files.pair z.file (Files.pair (block z.q.s.scale z.w z.visit.ell 1) (Files.pair z.q.rootDims r.pending))=_
  rw [src]
  unfold CursorState.group CursorState.dims Visit.word
  cases z with | mk v h b=>change v=r.v at zv;cases zv;rfl

end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.AddressReply.added
#print axioms Paper7.NativeDfsActive.CursorState.issue_event
