import Paper7.NativeDfsPlacedFrozen
import Paper7.NativeDfsRootFrame
/-! The original root and its emitted children satisfy a common
source invariant. Both active branch tests, strict descent, width
growth and all incidence-degree premises are generated from these
very graphs. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsNetwork NativeDfsNetwork.PacketPorts NativeDfsNetwork.Directory.Creation NativeGraphLabels
open NativePhysicalSlots.Packing

structure RootBounds (g:OriginalGraph) (C:ℕ):Prop where
  positive:0<g.delta
  degreeSize:g.delta≤g.s
  precision:0<g.p
  jet:0<g.ell
  wire:g.E≤C*g.s
  left:∀v,Fintype.card {i:Fin g.E//g.x i=v}≤degree g.s g.delta
  right:∀v,Fintype.card {i:Fin g.E//g.y i=v}≤degree g.s g.delta

structure Bounds (g:OriginalGraph) (n:Node):Prop where
  scale:n.scale=g.s
  delta:n.delta=g.delta
  ell:n.ell=g.ell
  initial:g.p≤n.p
  width:n.B=g.width
  grid:n.graph.a=NativePrinted.exponent (n.scale/n.delta).log2 n.depth
  path:8^n.depth*n.graph.E≤g.E
  charge:n.depth+Directory.charge (n.graph.V+n.graph.H) n.graph.E≤Directory.charge (g.V+g.H) g.E
  left:∀v,Fintype.card {i:Fin n.graph.E//n.graph.x i=v}≤degree n.scale n.delta
  right:∀v,Fintype.card {i:Fin n.graph.E//n.graph.y i=v}≤degree n.scale n.delta

theorem Bounds.root {g:OriginalGraph} {C:ℕ} (ok:RootBounds g C):Bounds g g.start.node:=
  ⟨rfl,rfl,rfl,le_rfl,rfl,rfl,by change 8^0*g.E≤g.E;simp,by change 0+Directory.charge (g.V+g.H) g.E≤Directory.charge (g.V+g.H) g.E;rw [Nat.zero_add],ok.left,ok.right⟩

theorem Bounds.next {g:OriginalGraph} (z:Ticket) (old:Bounds g z.q.z.node):Bounds g z.next:=by
  let q:=z.q
  have inc:q.z.p≤z.next.p:=(z.nominal ▸ Nat.le_add_right ..)
  have edges:=q.envelope.1
  have parent:8^q.s.depth*q.s.E≤g.E:=old.path
  have shrunk:8^(q.s.depth+1)*q.geometry.E≤g.E:=by
    rw [pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ edges.le).trans parent
  have drop:=q.drops
  have before:q.s.depth+Directory.charge (q.s.V+q.s.H) q.s.E≤Directory.charge (g.V+g.H) g.E:=old.charge
  have below:q.s.depth+1+q.potential≤Directory.charge (g.V+g.H) g.E:=by omega
  exact ⟨old.scale,old.delta,old.ell,old.initial.trans inc,old.width,rfl,shrunk,below,q.envelope.2.1,q.envelope.2.2⟩

def Bounds.parent {g:OriginalGraph} {n:Node} (b:Bounds g n) {C:ℕ} (ok:RootBounds g C)
    (large:Depth.threshold C≤(n.scale/n.delta).log2) (active:NativePrinted.leafThreshold n.scale (n.scale/n.delta).log2<n.graph.E):Parent where
  site:={scale:=n.scale,delta:=n.delta,depth:=n.depth,pos:=b.delta ▸ ok.positive,large:=by
           apply Nat.le_trans _ large
           change 6≤(131072*C+4)^2;nlinarith [Nat.zero_le (C*C)]
         E:=n.graph.E,V:=n.graph.V,H:=n.graph.H,x:=n.graph.x,y:=n.graph.y,Y:=n.graph.Y,X:=n.graph.X,
         active:=active,left:=b.left,right:=b.right}
  p:=n.p
  ell:=n.ell
  rootV:=g.V+g.H
  rootE:=g.E
  origins:=n.origin
  book:=n.book

theorem Bounds.parent_node {g:OriginalGraph} {n:Node} (b:Bounds g n) {C:ℕ} (ok:RootBounds g C)
    (large active):(b.parent ok large active).node=n:=by
  cases n with
  | mk graph s δ depth p ell B owner book=>
    cases graph with
    | mk E V H a x y Y X=>
      have w:B=g.width:=b.width
      have grid:a=NativePrinted.exponent (s/δ).log2 depth:=b.grid
      subst B;subst a;rfl

def Bounds.frozenScale {g:OriginalGraph} {n:Node} (b:Bounds g n) {C:ℕ} (ok:RootBounds g C)
    (large active):Placed.Scale (b.parent ok large active).site:=by
  refine ⟨C,large,?_⟩
  change 8^n.depth*n.graph.E≤C*n.scale
  rw [b.scale]
  exact b.path.trans ok.wire

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Bounds.next
#print axioms Paper7.NativeDfsActive.History.Bounds.parent_node
