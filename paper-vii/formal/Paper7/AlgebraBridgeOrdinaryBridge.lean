import Paper7.AlgebraBridgeOrdinaryGraphOps

/-! Graph-only bridge and connectedness tests on the actual adjacency
file. The side mask is obtained by rewriting the shadow, deleting the
specified two cells and running the ordinary reachability machine. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers

namespace ReachQuery
def shadowed (p:ReachQuery):ReachQuery:=⟨p.graph.shadow,p.root⟩

theorem shadow_component:Computes raw
    (fun p=>table (fun y=>decide (y∈PermissionBridgeReach.component
      (PermissionBridgeReach.shadow p.graph.edge) p.root))):=by
  have src:Computes raw raw:=(copy raw).computes
  have shadow:Computes raw (fun p=>p.graph.shadow.raw):=
    src.first.then_ (GraphFile.shadow_file.reindex ReachQuery.graph)
  exact (shadow.both src.second).then_ (original.reindex shadowed)

theorem connected:Computes raw
    (fun p=>[decide (PermissionBridgeReach.component
      (PermissionBridgeReach.shadow p.graph.edge) p.root=Finset.univ)]):=by
  have all_:=table_every (fun p:ReachQuery=>p.graph.n)
    (fun p y=>decide (y∈PermissionBridgeReach.component (PermissionBridgeReach.shadow p.graph.edge) p.root))
    (GraphFile.dimension raw ReachQuery.graph (copy raw).computes.first) shadow_component
  apply all_.congr
  intro p
  simp only [decide_eq_true_eq,Finset.eq_univ_iff_forall]

end ReachQuery
namespace ArcQuery
def shadowed (p:ArcQuery):ArcQuery:=⟨p.graph.shadow,p.first,p.second⟩
def sideQuery (p:ArcQuery):ReachQuery:=⟨p.shadowed.removed,p.first⟩

theorem side_file:Computes raw
    (fun p=>table (fun y=>decide (y∈PermissionBridgeCycles.side p.graph.edge p.first p.second))):=by
  have src:Computes raw raw:=(copy raw).computes
  have shadow:Computes raw (fun p=>p.graph.shadow.raw):=
    src.first.then_ (GraphFile.shadow_file.reindex ArcQuery.graph)
  have removed:Computes raw (fun p=>p.shadowed.removed.raw):=
    (shadow.both src.second).then_ (removed_file.reindex shadowed)
  exact (removed.both src.second.first).then_ (ReachQuery.original.reindex sideQuery)

theorem bridge:Computes raw
    (fun p=>[PermissionBridgeCycles.isBridge p.graph.edge p.first p.second]):=by
  have src:Computes raw raw:=(copy raw).computes
  have left:=GraphFile.read_edge raw ArcQuery.graph src.first ArcQuery.first ArcQuery.second
    src.second.first src.second.second
  have right:=GraphFile.read_edge raw ArcQuery.graph src.first ArcQuery.second ArcQuery.first
    src.second.second src.second.first
  have contains:=table_read (fun p:ArcQuery=>p.graph.n)
    (fun p y=>decide (y∈PermissionBridgeCycles.side p.graph.edge p.first p.second))
    ArcQuery.second src.second.second side_file
  apply (and_ (or_ left right) (negate contains)).congr
  intro p
  simp [PermissionBridgeCycles.isBridge,PermissionBridgeReach.shadow]

end ArcQuery
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.connected
#print axioms Paper7.PermissionBridgeOrdinary.ArcQuery.side_file
#print axioms Paper7.PermissionBridgeOrdinary.ArcQuery.bridge
