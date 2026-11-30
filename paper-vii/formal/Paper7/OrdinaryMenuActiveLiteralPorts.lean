import Paper7.OrdinaryMenuActualProbeDegrees
import Paper7.OrdinaryMenuBoundaryGenuine
import Paper7.NativeDfsPacketCreationEntry

/-! Original subdivided literal incidences are embedded in the actual
left endpoint tape of both public packings. Consequently the native
active-site degree test already controls the old formula on every
retained small root. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Actual
open NativeDfsNetwork.PacketPorts SourceSeats SourceFormula SourceHost SourceFilling NativeNetwork
open OrdinaryMenuPublic.Boundary.Literal
open scoped Classical

private theorem old_name (p:Formula) (i:Fin (M0 p)):
    finSumFinEquiv.symm (left p i)=sideOwner p.F (wire p i):=
  finSumFinEquiv.symm_apply_apply _

private theorem lift_names {A E X V:Type} {m n:ℕ}
    (wire:A↪E) (f:A→X) (g:E→V) (node:X→V) (end_:∀i,g (wire i)=node (f i))
    (ports:Fin m≃E) (sites:Fin n≃V) (i:A):
    sites.symm (g (ports ((wire.trans ports.symm.toEmbedding) i)))=sites.symm (node (f i)):=
  congrArg sites.symm ((congrArg g (ports.apply_symm_apply _)).trans (end_ i))

theorem signed_names (l:Layout):
    ∃(seat:Fin (M0 l.p)↪Fin l.M) (vertex:Fin (s0 l.p)→Fin l.variables_),
      ∀i,Layout.leftID ⟨l,seat i⟩=vertex (left l.p i):=by
  let ports:Fin l.M≃l.graph.E:=l.places_.name.trans
    (MarkedSeats.wire (halves (h:=l.h) l.pos) l.baseGraph_
      (base (sideOwner l.p.F) (rows l.p) (cols l.p) l.room (places l.p)))
  let put:Fin (M0 l.p)↪l.graph.E:=(wire l.p).toEmbedding.trans
    ⟨fun w=>.inl (.inl w),fun _ _ h=>Sum.inl.inj (Sum.inl.inj h)⟩
  let node:Fin (s0 l.p)→l.graph.V:=fun v=>.inl (.inl (finSumFinEquiv.symm v))
  have ends (i:Fin (M0 l.p)):l.graph.left (put i)=node (left l.p i):=by
    change Sum.inl (Sum.inl (sideOwner l.p.F (wire l.p i)))=
      Sum.inl (Sum.inl (finSumFinEquiv.symm (left l.p i)))
    rw [old_name]
  refine ⟨put.trans ports.symm.toEmbedding,(Layout.variableOrder l).name.symm∘node,?_⟩
  exact lift_names put (left l.p) l.graph.left node ends ports (Layout.variableOrder l).name

theorem positive_names (n:Physical):
    ∃(seat:Fin (M0 n.p)↪Fin n.obj.m) (vertex:Fin (s0 n.p)→Fin n.obj.v),
      ∀i,n.obj.lefts.symm (n.obj.N.left (n.obj.edges (seat i)))=vertex (left n.p i):=by
  let put:Fin (M0 n.p)↪n.obj.N.E:=(wire n.p).toEmbedding.trans ⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩
  let node:Fin (s0 n.p)→n.obj.N.V:=fun v=>.inl (finSumFinEquiv.symm v)
  have ends (i:Fin (M0 n.p)):n.obj.N.left (put i)=node (left n.p i):=by
    change Sum.inl (sideOwner n.p.F (wire n.p i))=Sum.inl (finSumFinEquiv.symm (left n.p i))
    rw [old_name]
  exact ⟨put.trans n.obj.edges.symm.toEmbedding,n.obj.lefts.symm∘node,
    lift_names put (left n.p) n.obj.N.left node ends n.obj.edges n.obj.lefts⟩

theorem checked_site (p:Formula) (s:ActiveSite) (scale:s.scale=2^lam p) (root:s.delta=1)
    (t:NativeMesh.Points (ar p) (lam p/131072))
    (seat:Fin (M0 p)↪Fin s.E) (vertex:Fin (s0 p)→Fin s.V)
    (literal:∀i,s.x (seat i)=vertex (left p i)):
    (∀i j,SourceFilling.adjust (originalLoad p i j)≤baseHeight p) ∧
    (∀i j,16*originalLoad p i j<Boundary.Literal.height_ p):=
  from_active p t s.x seat vertex literal (fun w=>by simpa only [scale,root] using s.left w)

#print axioms signed_names
#print axioms positive_names
#print axioms checked_site
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Actual
