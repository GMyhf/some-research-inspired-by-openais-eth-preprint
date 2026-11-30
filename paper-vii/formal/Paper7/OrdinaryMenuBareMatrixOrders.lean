import Paper7.OrdinaryMenuBareRestrictedGraph
import Paper7.OrdinaryMenuMatrixDecision

/-! Identify every first positive permission of the emitted file with the corresponding edge of the actual power-padded matrix. The labels retain their ordinal values. The original graph and that matrix have canonically corresponding unrooted Hamiltonian cycles. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
open OrdinaryMenuPublic OrdinaryMenuPublic.FixedSigns PermanentEncoding HCSwitch HCPermissions
open GlobalParityHamiltonianHard GlobalParityHamiltonianPermission
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParitySignedHost.raw actual

def paddedNames (p:Graph):Fin ((actual p).d+1) ≃ Fin (GlobalParityPaddedCount.N p.n):=finCongr (order p)

theorem padded_ordinal (p:Graph) (v:Fin ((actual p).d+1)):(paddedNames p v).val=v.val:=rfl

theorem placed (p:Graph):restricted (actual p):=by
  obtain ⟨neg,rest⟩:=fixed_ports p
  exact ⟨neg,fun e i hi=>(rest e i).trans (if_neg (Nat.ne_of_gt hi))⟩

theorem edge_at (p:Graph) (u v:Fin ((actual p).d+1)):
    OriginalGraph.graph (actual p) u v=
      GlobalParityPaddedCount.result (adjacency p) (paddedNames p u) (paddedNames p v):=by
  by_cases h:loopless ((actual p).d+1) u v=true
  · rw [OriginalGraph.graph,dif_pos h]
    let e:Edge (loopless ((actual p).d+1)):=⟨(u,v),h⟩
    have first:((OriginalGraph.first (actual p)).val)=0:=rfl
    exact ((fixed_ports p).2 e (OriginalGraph.first (actual p))).trans (if_pos first)
  · have same:u=v:=by
      by_contra neq
      exact h (decide_eq_true neq)
    subst v
    rw [OriginalGraph.graph,dif_neg h]
    exact (GlobalParityPaddedCount.diag (adjacency p) p.positive p.noLoop (paddedNames p u)).symm

def physicalTours (p:Graph):
    Supported (adjacency p) ≃ Supported (OriginalGraph.graph (actual p)):=
  (GlobalParityPaddedCount.tours (adjacency p) p.positive).trans
    (GlobalParityPaddedCount.renamed (paddedNames p) _ _ (edge_at p)).symm

theorem original_order_count (p:Graph):
    Nat.card (Supported (OriginalGraph.graph (actual p)))=cycles p:=
  (Nat.card_congr (physicalTours p)).symm

#print axioms padded_ordinal
#print axioms placed
#print axioms edge_at
#print axioms physicalTours
#print axioms original_order_count
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
