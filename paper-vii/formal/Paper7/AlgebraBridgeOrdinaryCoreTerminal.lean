import Paper7.AlgebraBridgeOrdinaryCoreScan
import Paper7.AlgebraBridgeOrdinaryTerminal

/-! Complete graph-only preprocessing for the hidden smaller core.
Tiny inputs, disconnected zeros, every failed candidate, all bridge
recursion and the final single request file are ordinary computations.
Only the selected numerical core query remains external. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeReach PermissionBridgeCycles PermissionBridgeBrute
open PermissionBridgeQuery (Plan arity answer value known)

theorem known_file {α:Type} (src:α→Word) (N k:α→ℕ)
    (counted:Computes src (fun p=>reply (width (N p)) (some (k p)))):
    Computes src (fun p=>optionalWord (N p) (some (known (k p)))):=by
  have number:=counted.then_ (dropOne (fun _:α=>true)
    (fun p=>NativeBinary.encode (width (N p)) (k p:FinitePrecision.Word (width (N p))))).computes
  exact (constant src [true]).computes.append (number.both (constant src [false]).computes)

namespace Source
def prepared (p:Source):Option Plan:=
  if p.base.graph.n≤6 then some (known p.base.cycleCount)
  else if component (shadow p.base.graph.edge) p.base.root=Finset.univ then p.scanned
  else some (known 0)

theorem original:Computes raw (fun p=>optionalWord p.base.graph.n p.prepared):=by
  let flag:=fun p:Source=>decide (p.base.graph.n≤6)
  have src:Computes raw raw:=(copy raw).computes
  have small:Computes raw (fun p=>[flag p]):=by
    apply (negate (lt_ (const raw 6) src.second.first.first)).congr
    intro p
    apply congrArg (fun b=>[b])
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,flag,decide_eq_true_eq,not_lt]
  have zero:Computes raw (fun p=>optionalWord p.base.graph.n (some (known 0))):=
    known_file raw (fun p=>p.base.graph.n) (fun _=>0)
      (src.second.then_ (ReachQuery.self_file.reindex Source.base) |>.then_
        (Endpoint.zero_reply.reindex (fun p:Source=>p.base.selfEndpoint)))
  have connected:=src.second.then_ (ReachQuery.connected.reindex Source.base)
  have big:Computes (fun p:{p:Source//flag p=false}=>p.val.raw)
      (fun p=>optionalWord p.val.base.graph.n p.val.prepared):=by
    apply (Loops.choose connected scanned_file zero |>.reindex Subtype.val).congr
    intro p
    have h:¬p.val.base.graph.n≤6:=of_decide_eq_false p.property
    dsimp only [Function.comp_apply]
    simp only [prepared,if_neg h,decide_eq_true_eq]
    split_ifs <;>rfl
  have little:Computes (fun p:{p:Source//flag p=true}=>p.val.raw)
      (fun p=>optionalWord p.val.base.graph.n p.val.prepared):=by
    let A:={p:Source//flag p=true}
    let s:=fun p:A=>p.val.raw
    let code:=fun p:A=>(⟨p.val.base,of_decide_eq_true p.property⟩:{p:ReachQuery//p.graph.n≤6})
    have count:= (copy s).second.computes.then_ (ReachQuery.tiny_file.reindex code)
    apply (known_file s (fun p=>p.val.base.graph.n) (fun p=>p.val.base.cycleCount) count).congr
    intro p
    have h:p.val.base.graph.n≤6:=of_decide_eq_true p.property
    simp only [prepared,if_pos h]
  exact cases_file raw _ flag small big little

theorem prepared_bound (p:Source) (q:Plan) (yes:p.prepared=some q):
    arity q≤p.limit ∧ arity q≤p.base.graph.n ∧ q.factor≤p.base.graph.n.factorial:=by
  unfold prepared at yes
  split at yes
  · obtain rfl:=Option.some.inj yes
    refine ⟨Nat.zero_le _,Nat.zero_le _,?_⟩
    simpa only [known,ReachQuery.cycleCount,Fintype.card_perm,Fintype.card_fin] using
      Finset.card_le_univ (tours p.base.graph.edge p.base.root)
  · split at yes
    · exact p.scanned_bound q yes
    · obtain rfl:=Option.some.inj yes
      exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem prepared_sound (p:Source) (q:Plan) (yes:p.prepared=some q):
    answer q value=Nat.card (Cycles p.base.graph.edge):=by
  unfold prepared at yes
  split at yes
  · obtain rfl:=Option.some.inj yes
    simpa only [answer,known,Option.elim_none,Nat.mul_one] using cycle_count p.base.graph.edge p.base.root
  · rename_i large
    split at yes
    · exact p.scanned_sound (by omega) q yes
    · rename_i broken
      obtain rfl:=Option.some.inj yes
      obtain ⟨x,out⟩:=not_forall.mp (fun all=>broken (Finset.eq_univ_of_forall all))
      letI:=disconnected p.base.graph.edge p.base.root x out
      simp [answer,known]

theorem prepared_complete (p:Source) (u v:Fin p.base.graph.n) (present:p.base.graph.edge u v=true)
    (level:Fin p.base.graph.n→ℕ) (bad:Fin p.base.graph.n→Bool)
    (law:PermissionBridgeMarked.Partial (delete p.base.graph.edge u v) level bad)
    (varies:∃b,level b≠level v) (budget:PermissionBridgeMarked.mass bad≤p.limit):
    ∃q,p.prepared=some q ∧ arity q≤p.limit ∧ answer q value=Nat.card (Cycles p.base.graph.edge):=by
  have accepted:∃q,p.prepared=some q:=by
    unfold prepared
    split
    · exact ⟨_,rfl⟩
    · split
      · exact p.scanned_complete u v present level bad law varies budget
      · exact ⟨_,rfl⟩
  obtain ⟨q,yes⟩:=accepted
  exact ⟨q,yes,(p.prepared_bound q yes).1,p.prepared_sound q yes⟩

end Source
end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Source.original
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Source.prepared_complete
