import Paper7.AlgebraBridgeOrdinaryNode
import Paper7.AlgebraBridgeOrdinarySplitValues
import Paper7.AlgebraPermissionBridgeCoverage

/-! Semantic contracts of the physically executed graph instruction.
The selected split, its exact product and its strict size decrease all
come from that instruction's actual first bridge. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open PermissionBridgeReach PermissionBridgeSplit PermissionBridgeBrute

namespace Endpoint
theorem inspect_cases (p:Endpoint) (P:Action→Prop)
    (leaf:∀k,p.leafValue=some k→P (.finish (some k)))
    (absent:p.leafValue=none→PermissionBridgeFind.find p.query.graph.edge=none→P (.finish none))
    (found:∀q:Found,q.endpoint=p→p.leafValue=none→P q.branch):P p.inspect:=by
  unfold inspect
  split
  · rename_i h
    unfold after
    split
    · rename_i hf
      exact absent h hf
    · rename_i e he
      exact found ⟨p,e,he⟩ rfl h
  · rename_i k h
    exact leaf k h

theorem finish_sound (p:Endpoint) (k:ℕ) (yes:p.inspect=.finish (some k)):k=p.count:=by
  apply inspect_cases p (fun a=>a=.finish (some k)→k=p.count) ?_ ?_ ?_ yes
  · intro v h eq
    have same:v=k:=Option.some.inj (Action.finish.inj eq)
    subst v
    exact (PermissionBridgeLeaf.sound p.query.graph.edge p.query.first p.query.second k h).trans
      (path_count p.query.graph.edge p.query.first p.query.second).symm
  · intro _ _ eq
    cases eq
  · intro q hp empty eq
    subst p
    have large:3≤q.endpoint.query.graph.n:=by
      have h:=PermissionBridgeEvaluator.large q.endpoint.query.graph.edge q.endpoint.query.first
        q.endpoint.query.second empty
      simpa only [Fintype.card_fin] using (show 3≤Fintype.card (Fin q.endpoint.query.graph.n) by omega)
    unfold Found.branch at eq
    split at eq
    · rename_i inside
      have hk:k=0:=(Option.some.inj (Action.finish.inj eq)).symm
      subst k
      letI:=PermissionBridgeSplit.zero_same q.endpoint.query.graph.edge q.cut.S q.cut.u q.cut.v
        q.cut.crossing q.endpoint.query.first q.endpoint.query.second q.cut.start
        (by simpa only [Fintype.card_fin] using large) inside
      rw [count,path_count]
      simp
    · split at eq
      · cases eq
      · rename_i absent_
        have hk:k=0:=(Option.some.inj (Action.finish.inj eq)).symm
        subst k
        letI:=PermissionBridgeSplit.zero_direction q.endpoint.query.graph.edge q.cut.S q.cut.u q.cut.v
          q.cut.crossing q.endpoint.query.first q.endpoint.query.second q.cut.start
          (Bool.eq_false_iff.mpr absent_)
        rw [count,path_count]
        simp

theorem fork_source (p l r:Endpoint) (yes:p.inspect=.fork l r):
    ∃q:Splitting,q.endpoint=p ∧ q.left.child=l ∧ q.right.child=r ∧
      p.leafValue=none ∧ q.endpoint.query.graph.edge q.toFound.cut.u.val q.toFound.cut.v.val=true:=by
  apply inspect_cases p (fun a=>a=.fork l r→_) ?_ ?_ ?_ yes
  · intro _ _ eq;cases eq
  · intro _ _ eq;cases eq
  · intro q hp empty eq
    subst p
    unfold Found.branch at eq
    split at eq
    · cases eq
    · rename_i outside
      split at eq
      · rename_i arc
        have child:=Action.fork.inj eq
        exact ⟨⟨q,outside⟩,rfl,child.1,child.2,empty,arc⟩
      · cases eq

theorem fork_contract (p l r:Endpoint) (yes:p.inspect=.fork l r):
    l.total=p.total ∧ r.total=p.total ∧
      l.query.graph.n+r.query.graph.n=p.query.graph.n ∧
      l.query.graph.n<p.query.graph.n ∧ r.query.graph.n<p.query.graph.n ∧
      p.count=l.count*r.count:=by
  obtain ⟨q,hp,hl,hr,empty,arc⟩:=fork_source p l r yes
  subst p l r
  have large:3≤q.endpoint.query.graph.n:=by
    have h:=PermissionBridgeEvaluator.large q.endpoint.query.graph.edge q.endpoint.query.first
      q.endpoint.query.second empty
    simpa only [Fintype.card_fin] using (show 3≤Fintype.card (Fin q.endpoint.query.graph.n) by omega)
  exact ⟨rfl,rfl,q.sizes,q.smaller.1,q.smaller.2,q.product large arc⟩

end Endpoint
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.finish_sound
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.fork_contract
