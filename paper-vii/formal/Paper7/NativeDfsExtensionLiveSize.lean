import Paper7.NativeDfsExtensionFrameSize
/-! All suspended files carry one immutable modulus. The bytes occupied by
partial sums, products, and returned messages depend on their width alone. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Space
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open NativeDfsActive.Storage (Small)
open NativeDfsActive.Control (prefixValue)
open Contour Physical
attribute [local irreducible] NativeDfsActive.Storage.Small NativeDfsActive.Parent.rooted NativeDfsActive.NodePoint.bank
set_option maxHeartbeats 200000
attribute [local irreducible] NativeDfsActive.Parent.file NativeDfsActive.NodePoint.file NativeGraphLabels.graphTag NativePhysicalSlots.Packing.packets NativeDfsOrigin.Table.recordFile data samples sample
attribute [local irreducible] probeValue VisitPlan.acc NativeDfsActive.Control.prefixValue
structure ProbeAt where
  mark:Mark
  i:ℕ
  fit:i≤mark.q.q.N
abbrev ProbeAt.root (p:ProbeAt):=p.mark.root
abbrev ProbeAt.frame (p:ProbeAt):=p.mark.q.state (p.mark.part.vs p.mark.t) p.mark.part.tail p.i
theorem ProbeAt.prefix_size:Small ProbeAt.root (fun p=>p.frame.geo.prefix_.length):=by
  let u:=fun p:ProbeAt=>p.mark.q.q.node
  have h:=Part.parent_size.reindex (fun p:ProbeAt=>p.mark.part)
  have idx:Small ProbeAt.root ProbeAt.i:=(Small.pointField (u:=u) h 8).of_le ProbeAt.fit
  exact ranges ProbeAt.root (fun p=>p.mark.sampled) ProbeAt.i (Part.degree_size.reindex (fun p:ProbeAt=>p.mark.part)) (Small.pointField (u:=u) h 7) idx
theorem ProbeAt.parts:Small ProbeAt.root (fun p=>p.frame.source.length) ∧ Small ProbeAt.root (fun p=>p.frame.geo.saved.length):=by
  have h:=Part.parent_size.reindex (fun p:ProbeAt=>p.mark.part)
  have i:Small ProbeAt.root (fun p=>(tally p.i).length):=((Small.pointField (u:=fun p:ProbeAt=>p.mark.q.q.node) h 8).of_le ProbeAt.fit).tally_
  have pt:=Mark.point_size.reindex ProbeAt.mark;have tail:=tail_size.reindex (fun p:ProbeAt=>p.mark.part)
  have dims:Small ProbeAt.root (fun p=>p.mark.q.q.node.dimensions.length):=(h.supplement (p:=fun r:ProbeAt=>r.mark.q.q.node.parent)).2
  exact ⟨(Part.mod_size.reindex (fun p:ProbeAt=>p.mark.part)).pair (pt.pair (i.pair (prefix_size.pair (dims.pair tail)))),pt.pair (i.pair (prefix_size.pair tail))⟩
structure CursorAt where
  mark:Mark
  probe:Fin mark.q.q.N
  i:ℕ
abbrev CursorAt.root (p:CursorAt):=p.mark.root
abbrev CursorAt.init_ (r:CursorAt):ProbeAt:=⟨r.mark,r.probe.val,r.probe.isLt.le⟩
abbrev CursorAt.v (r:CursorAt):=r.mark.q.visit r.probe
abbrev CursorAt.vs (r:CursorAt):=r.mark.part.vs r.mark.t r.probe
abbrev CursorAt.frame (r:CursorAt):=r.v.cursor (fun a=>prefixValue (r.vs a) 64) r.init_.frame.geo.saved r.i
abbrev CursorAt.back (r:CursorAt):=r.mark.q.back (r.mark.part.vs r.mark.t) r.mark.part.tail r.probe.val

theorem local_width {α:Type} {N:α→ℕ} (v:α→VisitPlan) (x:(r:α)→(v r).R)
    (h:Small N (fun r=>(v r).visit.q.z.rooted.length)) (e:Small N (fun r=>(v r).profile.e)):
    Small N (fun r=>(Leaf.block (v r).use (x r)).length):=by
  have w:=Small.pointField (u:=fun r=>(v r).visit.point) h 7
  simpa only [Leaf.block,bit_length] using e.mul w

theorem CursorAt.back_size:Small CursorAt.root (fun r=>r.back.source.length):=by
  have h:=Part.parent_size.reindex (fun r:CursorAt=>r.mark.part)
  change Small CursorAt.root (fun r=>(Files.pair r.mark.q.field.bytes (Files.pair (r.mark.q.got (r.mark.part.vs r.mark.t) r.probe.val)
    (Files.pair r.mark.q.q.node.dimensions r.init_.frame.geo.saved))).length)
  apply Small.pair (Part.mod_size.reindex (fun r:CursorAt=>r.mark.part))
  apply Small.pair
  · simp only [ProbesPlan.got,bit_length]
    exact (Part.degree_size.reindex (fun r:CursorAt=>r.mark.part)).mul (Small.pointField (u:=fun r:CursorAt=>r.mark.q.q.node) h 7)
  · apply Small.pair
    · exact (h.supplement (p:=fun r:CursorAt=>r.mark.q.q.node.parent)).2
    · exact ProbeAt.parts.2.reindex CursorAt.init_

theorem CursorAt.parts:Small CursorAt.root (fun r=>r.frame.source.length) ∧ Small CursorAt.root (fun r=>r.frame.pending.length):=by
  have h:=Part.parent_size.reindex (fun r:CursorAt=>r.mark.part)
  have mod_:Small CursorAt.root (fun r=>r.frame.field.bytes.length):=Part.mod_size.reindex (fun r:CursorAt=>r.mark.part)
  have vis:Small CursorAt.root (fun r=>r.frame.v.file.length):=h.visit (v:=fun r:CursorAt=>r.frame.v)
  have dims:Small CursorAt.root (fun r=>r.frame.dims.length):=(h.supplement (p:=fun r:CursorAt=>r.frame.v.q.z)).2
  have acc:Small CursorAt.root (fun r=>r.frame.acc.length):=by
    simp only [Physical.Cursor.acc,Leaf.block,bit_length]
    exact (Part.degree_size.reindex (fun r:CursorAt=>r.mark.part)).mul (Small.pointField (u:=fun r:CursorAt=>r.mark.q.q.node) h 7)
  have win:Small CursorAt.root (fun r=>r.frame.c.source.length):=h.window (u:=fun r:CursorAt=>r.frame.v.point) CursorAt.i
  have next:Small CursorAt.root (fun r=>(CircuitLanguages.Fields.bits r.frame.c.resume).length):=
    h.window (u:=fun r:CursorAt=>r.frame.v.point) (fun r:CursorAt=>r.i+1)
  have outer:Small CursorAt.root (fun r=>r.frame.continuation.length):=ProbeAt.parts.2.reindex CursorAt.init_
  constructor
  · simp only [Physical.Cursor.source,Physical.Cursor.payload,Physical.Cursor.tail]
    exact mod_.pair (vis.pair (win.pair (acc.pair (dims.pair outer))))
  · simp only [Physical.Cursor.pending]
    exact vis.pair (next.pair (acc.pair outer))
structure GroupAt where
  cursor:CursorAt
  addr:cursor.v.Pick
  g:Fin 64
abbrev GroupAt.root (r:GroupAt):=r.cursor.root
abbrev GroupAt.ticket (r:GroupAt):=r.cursor.v.ticket r.addr
abbrev GroupAt.frame (r:GroupAt):=groupFrame r.ticket r.g (prefixValue (r.cursor.vs r.addr) r.g.val) r.cursor.frame.pending
abbrev GroupAt.return_ (r:GroupAt):=Answer.mk r.frame (r.cursor.vs r.addr r.g)
abbrev GroupAt.done_ (r:GroupAt):=Address.mk r.cursor.frame (prefixValue (R:=r.cursor.v.R) (r.cursor.vs r.addr) 64)
theorem GroupAt.parts:Small GroupAt.root (fun r=>r.frame.source.length) ∧ Small GroupAt.root (fun r=>(replySource r.return_).length) ∧
    Small GroupAt.root (fun r=>r.done_.source.length):=by
  have h:=Part.parent_size.reindex (fun r:GroupAt=>r.cursor.mark.part)
  have deg:=Part.degree_size.reindex (fun r:GroupAt=>r.cursor.mark.part)
  have width:=Small.pointField (u:=fun r:GroupAt=>r.cursor.mark.q.q.node) h 7
  have f:Small GroupAt.root (fun r=>r.frame.ticket.profile.bytes.length):=Part.mod_size.reindex (fun r:GroupAt=>r.cursor.mark.part)
  have saved:Small GroupAt.root (fun r=>r.frame.continuation.length):=CursorAt.parts.2.reindex GroupAt.cursor
  have bytes:Small GroupAt.root (fun r=>r.frame.ticket.issued.file.length):=h.ticket (z:=fun r:GroupAt=>r.frame.ticket.issued)
  have word_:Small GroupAt.root (fun r=>(Leaf.block r.frame.ticket.use r.frame.acc).length):=by
    simp only [Leaf.block,bit_length];exact deg.mul width
  have final_:Small GroupAt.root (fun r=>(Leaf.block r.done_.cursor.use r.done_.value).length):=by
    simp only [Leaf.block,bit_length];exact deg.mul width
  have message:Small GroupAt.root (fun r=>(Leaf.block r.return_.group.ticket.use r.return_.value).length):=by
    simp only [Leaf.block,bit_length];exact deg.mul width
  have dims:Small GroupAt.root (fun r=>r.frame.ticket.issued.q.rootDims.length):=(h.supplement (p:=fun r:GroupAt=>r.frame.ticket.issued.q.z)).2
  have frame:Small GroupAt.root (fun r=>r.frame.source.length):=by
    simp only [Physical.Group.source,Physical.Group.inner,Physical.Group.tail]
    exact f.pair (bytes.pair (word_.pair (dims.pair saved)))
  refine ⟨frame,?_,?_⟩
  · change Small GroupAt.root (fun r=>(Files.pair r.frame.source (Leaf.block r.return_.group.ticket.use r.return_.value)).length+1)
    exact (frame.pair message).add (Small.const _ 1)
  · simp only [Physical.Address.source]
    exact f.pair (final_.pair (dims.pair saved))
end Paper7.NativeDfsExtension.Space
