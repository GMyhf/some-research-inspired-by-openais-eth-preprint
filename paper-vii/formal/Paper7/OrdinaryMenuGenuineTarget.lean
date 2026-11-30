import Paper7.OrdinaryMenuSourceEndpoints
import Paper7.OrdinaryMenuProbeWriter

/-! The probe target with the real signed formula as input. All stated
numbering identities hold for its unramified coefficient ring and its
actual public mode, even when these change between records. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open SourceSeats SourceFormula SourceFilling SourceHost NativeNetwork NativePackets MarkerHost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers NativePhysicalSlots
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuProbe
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes
structure Native where
  l:Layout
  d:Probe.Data
  t:FinitePrecision.Word (l.a+1)
namespace Native
abbrev T(n:Native):=SourceFormula.physicalTable n.l.p.F (fun _ _=>(1:Integral n.d.s n.d.ell))
abbrev q(n:Native):=target (sideOwner n.l.p.F) (rows n.l.p) (cols n.l.p) (places n.l.p)
  n.l.variables n.l.pos n.l.room n.d n.T n.t
def src(n:Native):=pair n.l.src (pair n.d.source (tally n.t.val))
theorem layout_:Prints src (Layout.src∘Native.l):=(copy src).first
theorem widths:Num src (fun n=>n.q.v) ∧ Num src (fun n=>n.q.c) ∧ Num src (fun n=>n.q.m):=
  ⟨layout_.then_ (vertices.reindex Native.l),layout_.then_ (clauses.reindex Native.l),layout_.then_ (cells.reindex Native.l)⟩
abbrev Edge:=At (fun n:Native=>n.q.m)
def edge(q:Edge):Layout.Site:=⟨q.1.l,q.2⟩
def edgeSrc:=indexed src (fun n=>n.q.m)
theorem edge_raw:Prints edgeSrc (site∘edge):=(copy edgeSrc).first.first.both (copy edgeSrc).second
theorem vertices_at (v:Edge):
    ((v.1.q.lefts).symm (v.1.q.N.left (v.1.q.edges v.2))).val=(leftID (edge v)).val ∧
    ((v.1.q.rights).symm (v.1.q.N.right (v.1.q.edges v.2))).val=(rightID (edge v)).val:=⟨rfl,rfl⟩
theorem incidence (b:Bool):Num edgeSrc (fun v:Edge=>if b then ((v.1.q.lefts).symm (v.1.q.N.left (v.1.q.edges v.2))).val
    else ((v.1.q.rights).symm (v.1.q.N.right (v.1.q.edges v.2))).val):=by
  cases b with
  |true=>exact edge_raw.then_ (left_file.reindex edge)
  |false=>exact edge_raw.then_ (right_file.reindex edge)
def material(q:Native):=q.q.N
theorem layout_models (l:Layout) (R:Type) [CommRing R]:
    contraction (OrdinaryMenu.graph (h:=l.h) (sideOwner l.p.F) (rows l.p) (cols l.p)
      (SourceFormula.physicalTable l.p.F (fun _ _=>(1:R))))=
      (Fintype.card {x:Fin l.p.n→Bool//DefinitionalCNF.Holds l.p.F x}:R):=by
  rw [OrdinaryMenu.original_count,SourceHost.subdivision,SourceFormula.tensor_value,CNFPortNetwork.models_sum]
  simp
theorem root (n:Native):contraction n.q.N=
    (Fintype.card {x:Fin n.l.p.n→Bool//DefinitionalCNF.Holds n.l.p.F x}:Integral n.d.s n.d.ell):=
  layout_models n.l _
end Native
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.vertices_at
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.root
