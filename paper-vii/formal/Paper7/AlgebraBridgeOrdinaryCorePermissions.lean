import Paper7.AlgebraBridgeOrdinaryCoreTerminal
import Paper7.AlgebraBridgeOrdinaryPermissions

/-! The same one-query preprocessing starts from the original positive
permission bit bank. Every replicated owner bit is read at its true
public ordinal before the graph is formed. All accepted plans evaluate
to the exact model count of the original immutable CNF. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files
open PermissionBridgeQuery (Plan arity answer value)

structure PermissionJob where
  input:PermissionFile
  limit:ℕ

namespace PermissionJob
def raw (p:PermissionJob):Word:=pair (tally p.limit) p.input.raw
def source (p:PermissionJob):Source:=⟨p.input.query,p.limit⟩

theorem source_file:Computes raw (fun p=>p.source.raw):=
  (copy raw).computes.first.both ((copy raw).computes.second.then_
    (PermissionFile.query_file.reindex PermissionJob.input))

theorem original:Computes raw (fun p=>optionalWord (p.input.d+1) p.source.prepared):=
  source_file.then_ (Source.original.reindex source)

theorem counted (p:PermissionJob) (large:2≤p.input.d+1) (q:Plan) (yes:p.source.prepared=some q):
    arity q≤p.limit ∧ answer q value=CopyCuts.countCNF p.input.root p.input.signs:=by
  have exact_:=p.source.prepared_sound q yes
  refine ⟨(p.source.prepared_bound q yes).1,exact_.trans ?_⟩
  apply (PermissionCoreModels.count p.input.root p.input.signs
    (fun x y=>PermissionBridgeTerminal.originalGraph p.input.signs x y=true) large ?_).symm
  intro e
  have ne:e.val.1≠e.val.2:=of_decide_eq_true e.property
  simp only [PermissionBridgeTerminal.originalGraph,dif_pos ne,decide_eq_true_eq]

theorem complete (p:PermissionJob) (large:2≤p.input.d+1) (u v:Fin (p.input.d+1))
    (present:p.input.graph.edge u v=true) (level:Fin (p.input.d+1)→ℕ) (bad:Fin (p.input.d+1)→Bool)
    (law:PermissionBridgeMarked.Partial (PermissionBridgeReach.delete p.input.graph.edge u v) level bad)
    (varies:∃b,level b≠level v) (budget:PermissionBridgeMarked.mass bad≤p.limit):
    ∃q,p.source.prepared=some q ∧ arity q≤p.limit ∧ answer q value=CopyCuts.countCNF p.input.root p.input.signs:=by
  obtain ⟨q,yes,_,_⟩:=p.source.prepared_complete u v present level bad law varies budget
  exact ⟨q,yes,p.counted large q yes⟩

end PermissionJob
end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.PermissionJob.original
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.PermissionJob.complete
