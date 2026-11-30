import Paper7.AlgebraBridgeOrdinaryCoreRunner
import Paper7.AlgebraBridgeOrdinaryCandidate

/-! A graph-only smaller-core candidate. The original directed arc,
deleted shadow and bridge are tested before accepting any numerical
factor. An oversized unresolved graph causes a skip. Every accepted
plan has its full request physically printed before the sole query. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeReach PermissionBridgeCycles PermissionBridgeBrute
open PermissionBridgeQuery (Plan arity answer value known)

def optionalWord (N:ℕ) (p:Option Plan):Word:=p.isSome::p.elim [] (word N)

structure Limited where
  candidate:Candidate
  limit:ℕ

namespace Limited
def raw (p:Limited):Word:=pair (tally p.limit) p.candidate.raw
def selected (p:Limited):Option Plan:=
  if p.candidate.base.graph.edge p.candidate.first p.candidate.second then
    if component (shadow p.candidate.arc.deleted.edge) p.candidate.base.root=Finset.univ then
      if (PermissionBridgeFind.find p.candidate.arc.deleted.edge).isSome then
        if arity (plan p.candidate.endpoint)≤p.limit then some (plan p.candidate.endpoint) else none
      else none
    else some (known 0)
  else none

theorem original:Computes raw (fun p=>optionalWord p.candidate.base.graph.n p.selected):=by
  have src:Computes raw raw:=(copy raw).computes
  have base:Computes raw (fun p=>p.candidate.raw):=src.second
  have endpoint:=base.then_ (Candidate.endpoint_file.reindex Limited.candidate)
  have deleted:=base.then_ (Candidate.deleted_file.reindex Limited.candidate)
  have present:=GraphFile.read_edge raw (fun p=>p.candidate.base.graph) base.first.first
    (fun p=>p.candidate.first) (fun p=>p.candidate.second) base.second.first base.second.second
  have connected:Computes raw
      (fun p=>[decide (component (shadow p.candidate.arc.deleted.edge) p.candidate.base.root=Finset.univ)]):=
    (deleted.both base.first.second).then_ (ReachQuery.connected.reindex (fun p:Limited=>p.candidate.removed))
  have found:=endpoint.then_ (Endpoint.has_bridge.reindex (fun p:Limited=>p.candidate.endpoint))
  have computed:=endpoint.then_ (CorePlan.original.reindex (fun p:Limited=>p.candidate.endpoint))
  have size:=computed.then_ (dimension_file.reindex
    (fun p:Limited=>(p.candidate.base.graph.n,plan p.candidate.endpoint)))
  have fits:Computes raw (fun p=>[decide (arity (plan p.candidate.endpoint)≤p.limit)]):=
    (negate (lt_ src.first size)).congr (fun p=>by
      apply congrArg (fun b=>[b])
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,not_lt])
  have accepted:Computes raw (fun p=>optionalWord p.candidate.base.graph.n (some (plan p.candidate.endpoint))):=
    (constant raw [true]).computes.append computed
  have zero:Computes raw (fun p=>optionalWord p.candidate.base.graph.n (some (known 0))):=by
    have number:=endpoint.then_ (Endpoint.zero_word.reindex (fun p:Limited=>p.candidate.endpoint))
    apply ((constant raw [true]).computes.append (number.both (constant raw [false]).computes)).congr
    intro p
    simp only [optionalWord,Option.isSome_some,Option.elim_some,word,known,
      requestWord,Option.isSome_none,Option.elim_none,Nat.cast_zero,List.cons_append,List.nil_append]
    rfl
  have unknown:Computes raw (fun p=>optionalWord p.candidate.base.graph.n none):=
    (constant raw [false]).computes
  apply (Loops.choose present (Loops.choose connected
    (Loops.choose found (Loops.choose fits accepted unknown) unknown) zero) unknown).congr
  intro p
  dsimp only [selected,Function.comp_apply,Candidate.endpoint]
  simp only [decide_eq_true_eq]
  split_ifs <;>rfl

theorem selected_bound (p:Limited) (q:Plan) (h:p.selected=some q):
    arity q≤p.limit ∧ arity q≤p.candidate.base.graph.n ∧
      q.factor≤p.candidate.base.graph.n.factorial:=by
  unfold selected at h
  split at h
  · split at h
    · split at h
      · split at h
        · rename_i fit
          obtain rfl:=Option.some.inj h
          exact ⟨fit,plan_arity p.candidate.endpoint,plan_factor p.candidate.endpoint⟩
        · cases h
      · cases h
    · obtain rfl:=Option.some.inj h
      exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · cases h

theorem sound (p:Limited) (large:3≤p.candidate.base.graph.n) (q:Plan) (yes:p.selected=some q):
    answer q value=Nat.card (Cycles p.candidate.base.graph.edge):=by
  unfold selected at yes
  split at yes
  · rename_i present
    split at yes
    · split at yes
      · rename_i hasBridge
        split at yes
        · obtain rfl:=Option.some.inj yes
          cases found:PermissionBridgeFind.find p.candidate.arc.deleted.edge with
          | none=>rw [found] at hasBridge;cases hasBridge
          | some e=>
            have count:=plan_exact p.candidate.endpoint
            change answer (plan p.candidate.endpoint) value=
              (paths (delete p.candidate.base.graph.edge p.candidate.first p.candidate.second)
                p.candidate.second p.candidate.first).card at count
            rw [path_count] at count
            exact count.trans (Nat.card_congr (PermissionBridgeCycles.cut p.candidate.base.graph.edge
              (by simpa only [Fintype.card_fin] using large) p.candidate.first p.candidate.second
                e.val.1 e.val.2 present e.property)).symm
        · cases yes
      · cases yes
    · rename_i disconnected
      obtain rfl:=Option.some.inj yes
      obtain ⟨x,out⟩:=not_forall.mp (fun all=>disconnected (Finset.eq_univ_of_forall all))
      letI:=cut_disconnected p.candidate.base.graph.edge p.candidate.first p.candidate.second
        p.candidate.base.root x out
      simp [answer,known]
  · cases yes

theorem complete (p:Limited)
    (present:p.candidate.base.graph.edge p.candidate.first p.candidate.second=true)
    (level:Fin p.candidate.base.graph.n→ℕ) (bad:Fin p.candidate.base.graph.n→Bool)
    (law:PermissionBridgeMarked.Partial p.candidate.arc.deleted.edge level bad)
    (varies:∃b,level b≠level p.candidate.second)
    (budget:PermissionBridgeMarked.mass bad≤p.limit):∃q,p.selected=some q:=by
  by_cases connected:component (shadow p.candidate.arc.deleted.edge) p.candidate.base.root=Finset.univ
  · obtain ⟨b,ne⟩:=varies
    have live:∃x y,isBridge p.candidate.arc.deleted.edge x y=true:=by
      rcases lt_or_gt_of_ne ne with h|h
      · exact PermissionBridgeDetection.detects_of_thin p.candidate.arc.deleted.edge level law.thin
          p.candidate.base.root connected (level b) b p.candidate.second le_rfl h
      · exact PermissionBridgeDetection.detects_of_thin p.candidate.arc.deleted.edge level law.thin
          p.candidate.base.root connected (level p.candidate.second) p.candidate.second b le_rfl h
    obtain ⟨x,y,hxy⟩:=live
    cases found:PermissionBridgeFind.find p.candidate.arc.deleted.edge with
    | none=>rw [PermissionBridgeFind.absent _ found x y] at hxy;cases hxy
    | some e=>
      have bound:arity (plan p.candidate.endpoint)≤p.limit:=
        (plan_budget p.candidate.endpoint level bad law).trans budget
      exact ⟨plan p.candidate.endpoint,by simp only [selected,present,if_true,connected,found,Option.isSome_some,bound]⟩
  · exact ⟨known 0,by simp only [selected,present,if_true,connected,if_false]⟩

end Limited
end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Limited.original
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Limited.sound
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Limited.complete
