import Paper7.NativeDfsMeteredCursor
/-! Counting the physical probe and mesh instructions keeps the whole
extension/jet block inside a single child return. The parameter for
jet length never multiplies the number of calls. -/
noncomputable section
namespace Paper7.NativeDfsActive.Meter
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile Control NativeDfsLeaf.RingFiles
open NativeDfsOrigin.Table NativeDfsLagrange.Original

structure ProbeSteps (op:Rule) (q:Probes) (tail:Word) (vs:q.Values):Prop where
  test (i:ℕ) (h:i≤q.N):let p:=q.state vs tail i;op (wrap .probe p.source) p.out
  scan (j:Fin q.N):CursorSteps op (q.visit j) q.pos (q.state vs tail j.val).saved (vs j)
  add_ (j:Fin q.N):let p:=q.state vs tail j.val
    let reply:=ProbeReply.mk p (block q.node.parent.site.scale (q.node.sheet 7) q.node.parent.ell (q.sample vs j.val))
    op (wrap .probeDone reply.source) (.advance (wrap .probe reply.next.source))

def probeRate (top n:ℕ):=top*cursorRate n+3

theorem probes (op:Rule) (q:Probes) (tail:Word) (vs:q.Values) (n d top:ℕ)
    (limit:∀j:Fin q.N,(q.visit j).point.bank.end_≤top) (step:ProbeSteps op q tail vs)
    (children:∀j:Fin q.N,∀a:Pick (q.visit j),∀g:Fin 64,Run op
      (wrap .node (groupChild (ticketFor (q.visit j) q.pos a) g).source)
      (block q.node.parent.site.scale (q.node.sheet 7) q.node.parent.ell (vs j a g)) n d) (i:ℕ) (hi:i≤q.N):
    Block op (wrap .probe (q.state vs tail i).source) (wrap .pointDone (q.state vs tail q.N).done_)
      ((q.N-i)*probeRate top n+1) (d+1):=by
  let p:=q.state vs tail i
  have test:op (wrap .probe p.source) p.out:=step.test i hi
  by_cases live:i<q.N
  · have lit:p.j<p.z.sheet 8:=live
    rw [ProbeCounter.out,if_pos lit] at test
    let j:Fin q.N:=⟨i,live⟩;let a:=q.visit j
    have work:=cursor op a rfl q.pos p.saved (vs j) n d (step.scan j) (children j)
    let got:=block q.node.parent.site.scale (q.node.sheet 7) q.node.parent.ell (q.sample vs i)
    let reply:=ProbeReply.mk p got
    have eq:q.sample vs i=probeValue a (vs j):=dif_pos live
    have target:cursorDone a (probeValue a (vs j)) p.saved=wrap .probeDone reply.source:=by
      change _=wrap .probeDone (Files.pair (block _ _ _ (q.sample vs i)) (Files.pair p.z.dimensions p.saved));rw [eq];rfl
    change Block op (wrap .cursor p.start) _ _ _ at work
    rw [target] at work
    have add_:op (wrap .probeDone reply.source) (.advance (wrap .probe reply.next.source)):=step.add_ j
    have next:reply.next=q.state vs tail (i+1):=by unfold ProbeReply.next Probes.state;rw [partial_samples];rfl
    rw [next] at add_
    have rest:=probes op q tail vs n d top limit step children (i+1) (by omega)
    have charge:(q.N-i)*probeRate top n=probeRate top n+(q.N-(i+1))*probeRate top n:=by
      rw [show q.N-i=1+(q.N-(i+1)) by omega,Nat.add_mul,Nat.one_mul]
    have fits:=Nat.mul_le_mul_right (cursorRate n) (limit j)
    exact ((((Block.advance test).join work).join (Block.advance add_)).join rest).weaken
      (by rw [charge];unfold probeRate;change a.point.bank.end_*cursorRate n≤top*cursorRate n at fits;omega) (by omega)
  · have last:i=q.N:=by omega
    subst i;rw [ProbeCounter.out,if_neg (show ¬p.j<p.z.sheet 8 from live)] at test
    exact (Block.advance test).weaken (by omega) (Nat.zero_le _)
termination_by q.N-i

structure FrameSteps (op:Rule) (z:Mesh) (vs:z.Values) (todo:List z.p.points) (rs:List (Entry z.parent.H)):Prop where
  entry:let s:=Sweep.mk z.p todo (recordFile rs);op (wrap .mesh s.source) s.out
  point (t:z.p.points) (rest:List z.p.points) (eqn:todo=t::rest):
    ProbeSteps op (z.probes t) (Files.pair (pointStream rest) (recordFile rs)) (vs t)
  replied (t:z.p.points) (rest:List z.p.points) (eqn:todo=t::rest):
    let r:=PointReply.mk (z.sampled vs t) rest (recordFile rs)
    op (wrap .pointDone r.source) (.advance (wrap .mesh r.next.source))
  ended (empty:todo=[]):let r:=z.finished rs;op (wrap .meshDone r.source) (.complete r.problem.output)

def pointRate (probes cursor n:ℕ):=probes*probeRate cursor n+3

attribute [local irreducible] NativeDfsOrigin.Table.recordFile NativeDfsOrigin.Table.Problem.output

theorem mesh (op:Rule) (z:Mesh) (vs:z.Values) (n d maxProbe maxCursor:ℕ)
    (pn:∀t,(z.probes t).N≤maxProbe) (cn:∀t,∀j:Fin (z.probes t).N,((z.probes t).visit j).point.bank.end_≤maxCursor)
    (children:∀t,∀j:Fin (z.probes t).N,∀a:Pick ((z.probes t).visit j),∀g:Fin 64,Run op
      (wrap .node (groupChild (ticketFor ((z.probes t).visit j) (z.probes t).pos a) g).source)
      (block z.p.site.scale ((z.probes t).node.sheet 7) z.p.ell (vs t j a g)) n d)
    (all_:List z.p.points) (hs:∀(done_ todo:List z.p.points),all_=done_++todo→FrameSteps op z vs todo (done_.flatMap (z.entries vs)))
    (done_ todo:List z.p.points) (order:all_=done_++todo):
    Run op (wrap .mesh (Sweep.mk z.p todo (recordFile (done_.flatMap (z.entries vs)))).source)
      (z.finished (all_.flatMap (z.entries vs))).problem.output (todo.length*pointRate maxProbe maxCursor n+2) (d+1):=by
  induction todo generalizing done_ with
  | nil=>
    have h:=hs done_ [] order
    have r:=Run.done (h.ended rfl)
    have eq:all_=done_:=by simpa only [List.append_nil] using order
    rw [eq]
    simpa only [List.length_nil,Nat.zero_mul,Nat.zero_add] using
      ((Block.advance h.entry).finish r).weaken (c:=2) (d:=d+1) (by decide) (Nat.zero_le _)
  | cons t rest ih=>
    let rs:=done_.flatMap (z.entries vs);let old:=recordFile rs
    let p:=z.probes t;let outer:=Files.pair (pointStream rest) old;let reply:=PointReply.mk (z.sampled vs t) rest old
    have h:=hs done_ (t::rest) order
    have running:=probes op p outer (vs t) n d maxCursor (cn t) (h.point t rest rfl) (children t) 0 (Nat.zero_le _)
    have end_:op (wrap .pointDone reply.source) (.advance (wrap .mesh reply.next.source)):=h.replied t rest rfl
    have next:reply.next=Sweep.mk z.p rest (recordFile ((done_++[t]).flatMap (z.entries vs))):=by
      unfold PointReply.next;rw [List.flatMap_append,List.flatMap_singleton,stream_join];rfl
    rw [next] at end_
    have more:=ih (done_++[t]) (by simpa only [List.append_assoc,List.singleton_append] using order)
    have work:=((Block.advance h.entry).join running).join (Block.advance end_)
    have bound:p.N*probeRate maxCursor n≤maxProbe*probeRate maxCursor n:=Nat.mul_le_mul_right _ (pn t)
    exact (work.finish more).weaken (by simp only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.sub_zero];unfold pointRate;omega) (by omega)

end Paper7.NativeDfsActive.Meter
#print axioms Paper7.NativeDfsActive.Meter.mesh
