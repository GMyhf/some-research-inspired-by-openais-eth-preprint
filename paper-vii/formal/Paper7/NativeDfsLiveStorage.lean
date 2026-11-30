import Paper7.NativeDfsSweepStorage
/-! Point, prefix, suspended group and return words on the live
ordinary stack. The current sum, product, samples and outer table use
separate finite blocks; their lengths do not depend on their values. -/
noncomputable section
namespace Paper7.NativeDfsActive.Storage
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsLeaf Control NativeDfsOrigin.Table
open NativeDfsBudget.Masked.Runtime CircuitLanguages CircuitLanguages.Preparation

attribute [local irreducible] Parent.rooted Parent.file NodePoint.file NodePoint.bank NativeDfsOrigin.Table.recordFile PermissionModulusLift.lifted
attribute [local irreducible] RingFiles.block NativeDfsLagrange.Original.samples prefixValue probeValue NativeGraphLabels.graphTag NativePhysicalSlots.Packing.packets
attribute [local irreducible] Small Probes.sample
set_option maxHeartbeats 500000

structure ProbeAt where
  mark:Mark
  i:ℕ
  fit:i≤mark.q.N
abbrev ProbeAt.root (p:ProbeAt):=p.mark.root
abbrev ProbeAt.frame (p:ProbeAt):=p.mark.q.state (p.mark.part.vs p.mark.t) p.mark.part.tail p.i

theorem ProbeAt.prefix_size:Small ProbeAt.root (fun p=>p.frame.prefix_.length):=by
  let v:=fun p:ProbeAt=>p.mark.q.node
  have h:Small ProbeAt.root (fun p=>(v p).parent.rooted.length):=Small.same _
  have index:Small ProbeAt.root ProbeAt.i:=Small.of_le (b:=ProbeAt.i) (Small.pointField (u:=v) h 8) ProbeAt.fit
  simp only [ProbeAt.frame,Probes.state]
  exact Small.sample (u:=v) (j:=ProbeAt.i) (fun p:ProbeAt=>p.mark.q.sample (p.mark.part.vs p.mark.t)) h index

theorem ProbeAt.parts:Small ProbeAt.root (fun p=>p.frame.source.length) ∧ Small ProbeAt.root (fun p=>p.frame.saved.length):=by
  have h:Small ProbeAt.root (fun p=>p.mark.q.node.parent.rooted.length):=Small.same _
  have i:=((h.pointField (u:=fun p:ProbeAt=>p.mark.q.node) 8).of_le ProbeAt.fit).tally_
  have pt:=Mark.point_size.reindex ProbeAt.mark;have tail:=tail_size.reindex (fun p:ProbeAt=>p.mark.part)
  exact ⟨pt.pair (i.pair (prefix_size.pair ((h.supplement (p:=fun r:ProbeAt=>r.mark.q.node.parent)).2.pair tail))),pt.pair (i.pair (prefix_size.pair tail))⟩

structure CursorAt where
  mark:Mark
  probe:Fin mark.q.N
  i:ℕ
abbrev CursorAt.root (p:CursorAt):=p.mark.root
abbrev CursorAt.init_ (r:CursorAt):ProbeAt:=⟨r.mark,r.probe.val,r.probe.isLt.le⟩
abbrev CursorAt.v (r:CursorAt):=r.mark.q.visit r.probe
abbrev CursorAt.vs (r:CursorAt):=r.mark.part.vs r.mark.t r.probe
abbrev CursorAt.frame (r:CursorAt):=cursorAt r.v (fun a=>prefixValue (r.vs a) 64) r.init_.frame.saved r.i
abbrev CursorAt.back (r:CursorAt):=ProbeReply.mk r.init_.frame
  (RingFiles.block r.v.q.s.scale r.v.w r.v.ell (r.mark.q.sample (r.mark.part.vs r.mark.t) r.probe.val))

theorem CursorAt.back_size:Small CursorAt.root (fun r=>r.back.source.length):=by
  have h:Small CursorAt.root (fun r=>r.v.q.z.rooted.length):=Small.same _
  have word_:=h.word_ (v:=CursorAt.v) (fun r=>r.mark.q.sample (r.mark.part.vs r.mark.t) r.probe.val)
  exact word_.pair ((h.supplement (p:=fun r:CursorAt=>r.v.q.z)).2.pair (ProbeAt.parts.2.reindex CursorAt.init_))

theorem CursorAt.parts:Small CursorAt.root (fun r=>r.frame.source.length) ∧ Small CursorAt.root (fun r=>r.frame.pending.length):=by
  have h:Small CursorAt.root (fun r=>r.v.q.z.rooted.length):=Small.same _
  have v:=h.visit (v:=CursorAt.v);have acc:=h.word_ (v:=CursorAt.v) (fun r=>r.frame.sum)
  have win:=h.window (u:=fun r:CursorAt=>r.v.point) CursorAt.i
  have next:=h.window (u:=fun r:CursorAt=>r.v.point) (fun r:CursorAt=>r.i+1)
  have outer:=ProbeAt.parts.2.reindex CursorAt.init_
  exact ⟨v.pair (win.pair (acc.pair ((h.supplement (p:=fun r:CursorAt=>r.v.q.z)).2.pair outer))),v.pair (next.pair (acc.pair outer))⟩

structure GroupAt where
  cursor:CursorAt
  addr:Pick cursor.v
  g:Fin 64
abbrev GroupAt.root (r:GroupAt):=r.cursor.root
abbrev GroupAt.ticket (r:GroupAt):=ticketFor r.cursor.v r.cursor.mark.q.pos r.addr
abbrev GroupAt.frame (r:GroupAt):=groupFrame r.ticket r.g (prefixValue (r.cursor.vs r.addr) r.g.val) r.cursor.frame.pending
abbrev GroupAt.return_ (r:GroupAt):=GroupReply.mk r.frame (r.cursor.vs r.addr r.g)
abbrev GroupAt.done_ (r:GroupAt):=AddressReply.mk r.cursor.frame (prefixValue (R:=Work r.cursor.v) (r.cursor.vs r.addr) 64)

theorem GroupAt.parts:Small GroupAt.root (fun r=>r.frame.source.length) ∧ Small GroupAt.root (fun r=>r.return_.source.length) ∧
    Small GroupAt.root (fun r=>r.done_.source.length):=by
  have h:Small GroupAt.root (fun r=>r.cursor.v.q.z.rooted.length):=Small.same _
  have saved:=CursorAt.parts.2.reindex GroupAt.cursor
  have bytes:=h.ticket (z:=fun r:GroupAt=>r.frame.ticket)
  have word_:=h.word_ (v:=fun r:GroupAt=>r.frame.ticket.visit) (fun r=>r.frame.value)
  have final_:=h.word_ (v:=fun r:GroupAt=>r.cursor.v) (fun r=>r.done_.value)
  have message:=h.word_ (v:=fun r:GroupAt=>r.frame.ticket.visit) (fun r=>r.return_.y)
  have frame:Small GroupAt.root (fun r=>r.frame.source.length):=bytes.pair (word_.pair ((h.supplement (p:=fun r:GroupAt=>r.cursor.v.q.z)).2.pair saved))
  refine ⟨frame,?_,final_.pair ((h.supplement (p:=fun r:GroupAt=>r.cursor.v.q.z)).2.pair saved)⟩
  change Small GroupAt.root (fun r=>(Files.pair r.frame.source (r.return_.data.word r.return_.y)).length+1)
  exact (frame.pair message).add (Small.const _ 1)

end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.GroupAt.parts
