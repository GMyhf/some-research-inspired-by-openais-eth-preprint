import Paper7.NativeDfsProbeEvaluation
/-! All retained mesh points are visited in the printed order. A
completed point appends all of its nominal Taylor rows to the same
physical table. The last transition runs Hermite on exactly this
table and emits the full parent result once. -/
noncomputable section
namespace Paper7.NativeDfsActive.Control
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf.RingFiles NativeDfsOrigin.Table NativeDfsLagrange.Original

structure Mesh where
  parent:Recovery.Live
  jet:0<parent.z.ell
  charge:NativeDfsNetwork.Directory.charge (parent.z.site.V+parent.z.site.H) parent.z.site.E≤
    NativeDfsNetwork.Directory.charge parent.z.rootV parent.z.rootE
  depth:parent.z.site.depth+1<2^parent.z.B
  scaled:parent.z.site.E≤parent.z.site.scale*parent.z.site.scale/2

abbrev Mesh.p (z:Mesh):=z.parent.z
def Mesh.probes (z:Mesh) (t:z.p.points):Probes:=
  ⟨⟨z.p,t⟩,z.charge,z.depth,z.scaled,Nat.add_pos_left z.parent.ppos _⟩
abbrev Mesh.Values (z:Mesh):=(t:z.p.points)→(z.probes t).Values
def Mesh.sampled (z:Mesh) (vs:z.Values) (t:z.p.points):Sampled:=
  ⟨⟨z.p,t⟩,z.parent.ppos,z.jet,z.scaled,(z.probes t).sample (vs t)⟩
def Mesh.entries (z:Mesh) (vs:z.Values) (t:z.p.points):List (Entry z.parent.H):=
  List.ofFn (z.sampled vs t).entry
def Mesh.finished (z:Mesh) (rs:List (Entry z.parent.H)):Recovery.Completed:=⟨z.parent,rs⟩

theorem stream_join {q:NativeDfsOrigin.Table.Parent} (l r:List (Entry q)):
    recordFile (l++r)=recordFile l++recordFile r:=by rw [record_flat, List.flatMap_append,←record_flat,←record_flat]

theorem mesh_at (D:Routine) (r:Sweep):Allows D (wrap .mesh r.source) r.out:=⟨0,0,Transfer.stage (0:Fin 9) r⟩
theorem point_reply (D:Routine) (r:PointReply):Allows D (wrap .pointDone r.source) (.advance (wrap .mesh r.next.source)):=
  ⟨0,0,Transfer.stage (7:Fin 9) r⟩
theorem mesh_end (D:Routine) (r:Recovery.Completed):Allows D (wrap .meshDone r.source) (.complete r.problem.output):=
  ⟨0,0,Transfer.stage (8:Fin 9) r⟩

def Mesh.Children (D:Routine) (z:Mesh) (v:z.Values):Type:=
  (t:z.p.points)→let q:=z.probes t
  (j:Fin q.N)→(a:Pick (q.visit j))→(g:Fin 64)→Evaluation (Allows D)
    (wrap .node (groupChild (ticketFor (q.visit j) q.pos a) g).source)
    (block z.p.site.scale (q.node.sheet 7) z.p.ell (v t j a g))

def walkMesh (D:Routine) (z:Mesh) (v:z.Values) (children:Mesh.Children D z v) (todo:List z.p.points)
    (rows:List (Entry z.parent.H)):
    Evaluation (Allows D) (wrap .mesh (Sweep.mk z.p todo (recordFile rows)).source)
      (z.finished (rows++todo.flatMap (z.entries v))).problem.output:=by
  induction todo generalizing rows with
  | nil=>
    have start:=mesh_at D (Sweep.mk z.p [] (recordFile rows))
    rw [List.flatMap_nil,List.append_nil]
    exact .advanced start (.returned (mesh_end D (z.finished rows)))
  | cons t rest ih=>
    let old:=recordFile rows
    let p:=z.probes t
    let outer:=Files.pair (pointStream rest) old
    let sampled:=z.sampled v t
    let reply:=PointReply.mk sampled rest old
    have initial:=mesh_at D (Sweep.mk z.p (t::rest) old)
    have running:=walkProbes D p outer (v t) (children t) 0 (Nat.zero_le _)
    have end_:=point_reply D reply
    let more:=z.entries v t
    have next:reply.next=Sweep.mk z.p rest (recordFile (rows++more)):=by
      unfold PointReply.next
      rw [stream_join];rfl
    rw [next] at end_
    have later:=ih (rows++more)
    rw [List.flatMap_cons,←List.append_assoc]
    exact .advanced initial (running.then_ (.advanced end_ later))

end Paper7.NativeDfsActive.Control
#print axioms Paper7.NativeDfsActive.Control.walkMesh
