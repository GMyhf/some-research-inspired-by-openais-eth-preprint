import Paper7.AlgebraBridgeOrdinaryRunner

/-! One cycle candidate is checked by a real ordinary graph-only
program. It deletes its actual directed edge, tests connectivity and
the original first bridge, then executes the complete recursive path
machine on the actual reversed endpoints. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeReach PermissionBridgeCycles PermissionBridgeBrute

structure Candidate where
  base:ReachQuery
  first:Fin base.graph.n
  second:Fin base.graph.n

namespace Candidate
def raw (p:Candidate):Word:=pair p.base.raw (pair (tally p.first.val) (tally p.second.val))
def arc (p:Candidate):ArcQuery:=⟨p.base.graph,p.first,p.second⟩
def removed (p:Candidate):ReachQuery:=⟨p.arc.deleted,p.base.root⟩
def endpoint (p:Candidate):Endpoint:=⟨p.base.graph.n,⟨p.arc.deleted,p.second,p.first⟩,le_rfl⟩
def answer (p:Candidate):Option ℕ:=
  if p.base.graph.edge p.first p.second then
    if component (shadow p.arc.deleted.edge) p.base.root=Finset.univ then
      if (PermissionBridgeFind.find p.arc.deleted.edge).isSome then p.endpoint.answer else none
    else some 0
  else none

theorem deleted_file:Computes raw (fun p=>p.arc.deleted.raw):=
  ((copy raw).computes.first.first.both (copy raw).computes.second).then_
    (ArcQuery.deleted_file.reindex arc)

theorem endpoint_file:Computes raw (fun p=>p.endpoint.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  exact src.first.first.first.both (deleted_file.both (src.second.second.both src.second.first))

theorem original:Computes raw (fun p=>reply (width p.base.graph.n) p.answer):=by
  have src:Computes raw raw:=(copy raw).computes
  have present:=GraphFile.read_edge raw (fun p=>p.base.graph) src.first.first
    Candidate.first Candidate.second src.second.first src.second.second
  have connected:Computes raw
      (fun p=>[decide (component (shadow p.arc.deleted.edge) p.base.root=Finset.univ)]):=
    (deleted_file.both src.first.second).then_ (ReachQuery.connected.reindex removed)
  have found:=endpoint_file.then_ (Endpoint.has_bridge.reindex endpoint)
  have value:=endpoint_file.then_ (Endpoint.original.reindex endpoint)
  have unknown:=endpoint_file.then_ (Endpoint.none_reply.reindex endpoint)
  have zero:=endpoint_file.then_ (Endpoint.zero_reply.reindex endpoint)
  apply (Loops.choose present (Loops.choose connected (Loops.choose found value unknown) zero) unknown).congr
  intro p
  dsimp only [answer,Function.comp_apply,endpoint]
  simp only [decide_eq_true_eq]
  split_ifs <;>rfl

theorem sound (p:Candidate) (large:3≤p.base.graph.n) (k:ℕ) (yes:p.answer=some k):
    k=Nat.card (Cycles p.base.graph.edge):=by
  unfold answer at yes
  split at yes
  · rename_i present
    split at yes
    · split at yes
      · rename_i hasBridge
        cases found:PermissionBridgeFind.find p.arc.deleted.edge with
        | none=>rw [found] at hasBridge;cases hasBridge
        | some e=>
          have count:=p.endpoint.answer_sound k yes
          change k=(paths (delete p.base.graph.edge p.first p.second) p.second p.first).card at count
          rw [path_count] at count
          exact count.trans (Nat.card_congr (PermissionBridgeCycles.cut p.base.graph.edge
            (by simpa only [Fintype.card_fin] using large) p.first p.second e.val.1 e.val.2 present e.property)).symm
      · cases yes
    · rename_i disconnected
      obtain ⟨x,out⟩:=not_forall.mp (fun all=>disconnected (Finset.eq_univ_of_forall all))
      letI:=cut_disconnected p.base.graph.edge p.first p.second p.base.root x out
      exact (Option.some.inj yes).symm.trans (by simp)
  · cases yes

theorem complete (p:Candidate) (present:p.base.graph.edge p.first p.second=true)
    (level:Fin p.base.graph.n→ℕ) (law:PermissionBridgeLayout.Shape p.arc.deleted.edge level)
    (varies:∃b,level b≠level p.second):∃k,p.answer=some k:=by
  by_cases connected:component (shadow p.arc.deleted.edge) p.base.root=Finset.univ
  · obtain ⟨b,ne⟩:=varies
    have live:∃x y,isBridge p.arc.deleted.edge x y=true:=by
      rcases lt_or_gt_of_ne ne with h|h
      · exact PermissionBridgeDetection.detects p.arc.deleted.edge level law p.base.root connected
          (level b) b p.second le_rfl h
      · exact PermissionBridgeDetection.detects p.arc.deleted.edge level law p.base.root connected
          (level p.second) p.second b le_rfl h
    obtain ⟨x,y,hxy⟩:=live
    cases found:PermissionBridgeFind.find p.arc.deleted.edge with
    | none=>rw [PermissionBridgeFind.absent _ found x y] at hxy;cases hxy
    | some e=>
      refine ⟨p.endpoint.count,?_⟩
      have value:=p.endpoint.answer_complete ⟨level,law⟩
      simp only [answer,present,if_true,connected,found,Option.isSome_some]
      exact value
  · exact ⟨0,by simp only [answer,present,if_true,connected,if_false]⟩

end Candidate
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Candidate.original
#print axioms Paper7.PermissionBridgeOrdinary.Candidate.sound
#print axioms Paper7.PermissionBridgeOrdinary.Candidate.complete
