import Paper7.NativeDfsExtensionProbeRun
import Paper7.NativeDfsExtensionPoint
import Paper7.NativeDfsMeshEvaluation
/-! The original point menu is traversed once. Every completed block appends
all the rows for that point to the one parent table; the last step consumes
the complete accumulated record file. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Contour
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open NativeDfsActive (wrap pointStream)
open NativeDfsActive.Control (Mesh stream_join)
open NativeDfsActive.Meter (Rule Run Block probeRate pointRate)
open NativeDfsOrigin.Table
open Physical
structure MeshPlan where
  field : BinaryProfile
  mesh : Mesh
  room : ∀t:mesh.p.points,(mesh.probes t).N≤2^field.e
abbrev MeshPlan.p (z:MeshPlan):=z.mesh.p
abbrev MeshPlan.live (z:MeshPlan):Live:=⟨z.field,z.mesh.parent⟩
abbrev MeshPlan.h (z:MeshPlan):=z.live.parent
def MeshPlan.q (z:MeshPlan) (t:z.p.points):ProbesPlan:=⟨z.field,z.mesh.probes t,z.room t⟩
abbrev MeshPlan.V (z:MeshPlan):=(t:z.p.points)→(z.q t).V
def MeshPlan.sampled (z:MeshPlan) (vs:z.V) (t:z.p.points):MeshPoint:=
  ⟨z.field,(z.q t).q.node,z.mesh.parent.ppos,z.room t,sample z.field (z.q t).q (vs t)⟩
def MeshPlan.entries (z:MeshPlan) (vs:z.V) (t:z.p.points):List (Entry z.h):=(z.sampled vs t).input.records
def MeshPlan.finished (z:MeshPlan) (rs:List (Entry z.h)):NativeDfsExtension.Recovery:=⟨z.live,rs⟩
def MeshPlan.sweep (z:MeshPlan) (todo:List z.p.points) (rs:List (Entry z.h)):Physical.Sweep:=
  ⟨z.field,⟨z.p,todo,recordFile rs⟩⟩
def MeshPlan.reply (z:MeshPlan) (vs:z.V) (t:z.p.points) (rest:List z.p.points) (rs:List (Entry z.h)):Physical.Point:=
  ⟨z.sampled vs t,rest,recordFile rs⟩
structure FrameSteps (op:Rule) (z:MeshPlan) (vs:z.V) (todo:List z.p.points) (rs:List (Entry z.h)):Prop where
  entry:let s:=z.sweep todo rs;op (wrap .mesh s.source) s.event
  point (t:z.p.points) (rest:List z.p.points) (eqn:todo=t::rest):
    ProbeSteps op (z.q t) (Files.pair (pointStream rest) (recordFile rs)) (vs t)
  replied (t:z.p.points) (rest:List z.p.points) (eqn:todo=t::rest):
    let r:=z.reply vs t rest rs
    op (wrap .pointDone r.source) r.event
  ended (empty:todo=[]):let r:=z.finished rs;op (wrap .meshDone (endSource r)) (.complete r.problem.output)

attribute [local irreducible] recordFile Problem.output
theorem mesh (op:Rule) (z:MeshPlan) (vs:z.V) (n d maxProbe maxCursor:ℕ)
    (pn:∀t,(z.q t).q.N≤maxProbe) (cn:∀t,∀j:Fin (z.q t).q.N,((z.q t).visit j).bank.end_≤maxCursor)
    (children:∀t,∀j:Fin (z.q t).q.N,∀a:((z.q t).visit j).Pick,∀g:Fin 64,Run op
      (wrap .node (childSource (((z.q t).visit j).ticket a) g)) (Leaf.block ((z.q t).visit j).use (vs t j a g)) n d)
    (all_:List z.p.points) (hs:∀(done_ todo:List z.p.points),all_=done_++todo→FrameSteps op z vs todo (done_.flatMap (z.entries vs)))
    (done_ todo:List z.p.points) (order:all_=done_++todo):
    Run op (wrap .mesh (z.sweep todo (done_.flatMap (z.entries vs))).source)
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
    let p:=z.q t;let outer:=Files.pair (pointStream rest) old;let reply:=z.reply vs t rest rs
    have h:=hs done_ (t::rest) order
    have running:=probes op p outer (vs t) n d maxCursor (cn t) (h.point t rest rfl) (children t) 0 (Nat.zero_le _)
    have end_:op (wrap .pointDone reply.source) (.advance (wrap .mesh reply.next.source)):=h.replied t rest rfl
    have next:reply.next=z.sweep rest ((done_++[t]).flatMap (z.entries vs)):=by
      unfold Physical.Point.next MeshPlan.sweep
      rw [List.flatMap_append,List.flatMap_singleton,stream_join];rfl
    rw [next] at end_
    have more:=ih (done_++[t]) (by simpa only [List.append_assoc,List.singleton_append] using order)
    have work:=((Block.advance h.entry).join running).join (Block.advance end_)
    have bound:p.q.N*probeRate maxCursor n≤maxProbe*probeRate maxCursor n:=Nat.mul_le_mul_right _ (pn t)
    exact (work.finish more).weaken (by simp only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.sub_zero];unfold pointRate;omega) (by omega)
end Paper7.NativeDfsExtension.Contour
