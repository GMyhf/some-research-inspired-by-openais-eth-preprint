import Paper7.NativeDfsHistoryHermite
import Paper7.NativeDfsNodeOperation
/-! A node entered by the public cutoff carries the exact root dimensions
and actual bounds. Reframing leaves its archive intact. Each of the 64
issued group tickets has strictly fewer edges and satisfies the same
invariant with the same original entry device. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open NativeDfsNetwork NativeDfsNetwork.Directory.Creation

structure Legal (a:Leaf):Prop where
  bounds:Bounds a.h.g a.n
  vertices:a.r.rootV=a.h.g.V+a.h.g.H
  edges:a.r.rootE=a.h.g.E

theorem Legal.input {a:Leaf} (v:Legal a) {C:ℕ} (root:RootBounds a.h.g C):
    Control.ordinaryInput a.r:=by
  change 0<a.n.delta ∧ a.n.delta≤a.n.scale
  rw [v.bounds.delta,v.bounds.scale]
  exact ⟨root.positive,root.degreeSize⟩

theorem Leaf.reframe (a:Leaf) (p:Parent) (n:p.node=a.n) (v:p.rootV=a.r.rootV) (e:p.rootE=a.r.rootE)
    (sc:Placed.Scale p.site) (wp:0<p.p) (jet:0<p.ell)
    (charge:Directory.charge (p.site.V+p.site.H) p.site.E≤Directory.charge p.rootV p.rootE)
    (depth:p.site.depth+1<2^p.B):∃b:Level,b.z=p ∧ b.before=a:=by
  cases a with
  | mk h r hist ok=>
    cases r with
    | mk node rootV rootE width=>
      change p.node=node at n
      change p.rootV=rootV at v
      change p.rootE=rootE at e
      subst node;subst rootV;subst rootE
      let live:Recovery.Live:=⟨p,wp,(sc.mesh p.site).1⟩
      let mesh:Control.Mesh:=⟨live,jet,charge,depth,sc.scaled p.site⟩
      exact ⟨⟨h,mesh,sc,hist,ok⟩,rfl,rfl⟩

theorem Legal.active {a:Leaf} (legal:Legal a) {C:ℕ} (root:RootBounds a.h.g C)
    (hit:Control.keeps (Depth.threshold C) a.r=true):
    ∃b:Level,b.before=a:=by
  change decide (Depth.threshold C≤(a.n.scale/a.n.delta).log2 ∧
    NativePrinted.leafThreshold a.n.scale (a.n.scale/a.n.delta).log2<a.n.graph.E)=true at hit
  obtain ⟨high,large⟩:=of_decide_eq_true hit
  let p:=legal.bounds.parent root high large
  let sc:=legal.bounds.frozenScale root high large
  have charge:p.site.depth+Directory.charge (p.site.V+p.site.H) p.site.E≤
      Directory.charge p.rootV p.rootE:=legal.bounds.charge
  have room:p.site.depth+1≤p.B:=by
    change p.site.depth+1≤Directory.charge p.rootV p.rootE+1
    omega
  have pos:0<p.p:=root.precision.trans_le legal.bounds.initial
  have ell:0<p.ell:=by change 0<a.n.ell;rw [legal.bounds.ell];exact root.jet
  obtain ⟨b,_,before⟩:=a.reframe p (legal.bounds.parent_node root high large)
    legal.vertices.symm legal.edges.symm sc pos ell (by omega) (room.trans_lt Nat.lt_two_pow_self)
  exact ⟨b,before⟩

theorem Level.legal_child (b:Level) (legal:Legal b.before)
    (t:b.z.points) (j:Fin (b.q t).N) (a:Control.Pick ((b.q t).visit j)) (g:Fin 64):
    Legal (b.link t j a g).site:=
  ⟨Bounds.next (b.link t j a g).z legal.bounds,legal.vertices,legal.edges⟩

theorem Level.smaller (b:Level) (t:b.z.points) (j:Fin (b.q t).N)
    (a:Control.Pick ((b.q t).visit j)) (g:Fin 64):
    (b.link t j a g).site.n.graph.E<b.before.n.graph.E:=by
  let q:=(b.link t j a g).q
  have small:=q.envelope.1
  change q.geometry.E<q.s.E
  omega

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Legal.active
#print axioms Paper7.NativeDfsActive.History.Level.smaller
