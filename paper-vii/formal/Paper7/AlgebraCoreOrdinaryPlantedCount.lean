import Paper7.AlgebraCoreOrdinaryPlantedLabels
import Paper7.AlgebraPermissionPlantedCount
import Paper7.AlgebraPermissionCorePhysical

/-! The graph actually printed by the ordinary constructor has exactly
the original directed core endpoint-path count. A bijection sends each
original path through the uniquely computed trailer and back. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionPlantedOrder PermissionPlantedCut PermissionPathRelabel
open scoped Classical

namespace Planted
def predicate (p:Planted) (x y:p.plant.input.arena):Prop:=p.graph.edge x.val y.val=true
def entryVertex (p:Planted):p.plant.input.arena:=⟨p.first,p.plant.input.first_inside⟩
def exitVertex (p:Planted):p.plant.input.arena:=⟨p.last,p.plant.last_inside⟩

theorem counted (p:Planted) (different:p.first≠p.last):
    PermissionCorePhysical.count p.predicate p.entryVertex p.exitVertex=
      PermissionCorePhysical.count (fun i j=>p.core.edge i j=true) p.start p.plant.finish:=by
  let cut_:=PermissionPlantedCount.equiv (fun i j=>p.core.edge i j=true) p.start p.plant.finish
    p.trailer.permutation p.trailer.chosen
  let land:=PermissionPathRelabel.equiv (G:=edges (fun i j=>p.core.edge i j=true) p.start p.plant.finish
      p.trailer.permutation p.trailer.chosen) (H:=p.predicate)
    (p.labels different) entry exit (fun a b=>(p.graph_at different a b).symm)
  exact (Nat.card_congr (cut_.trans land)).symm

theorem safe (p:Planted) (different:p.first≠p.last) (x y:Fin p.plant.input.host.n)
    (edge:p.graph.edge x y=true):x≠y ∧ p.plant.input.host.edge x y=false:=by
  obtain ⟨a,b,ax,by_,arc⟩:=(p.graph_lifted x y).mp edge
  subst x
  subst y
  have separate (i j:p.Nodes) (ne:i≠j):p.label i≠p.label j:=fun eq=>ne (p.label_injective different eq)
  rcases a with bit|(i|k)
  · cases bit
    · change b=PermissionPlantedOrder.core p.start at arc
      subst b
      exact ⟨separate _ _ (by intro h;cases h),(p.plant.input.placed p.start).2.2.2⟩
    · exact arc.elim
  · rcases arc with ⟨j,rfl,allowed⟩|⟨rfl,rfl⟩
    · have ne:i≠j:=by
        intro eq
        change p.plant.input.core.edge i j=true at allowed
        rw [←eq,p.plant.input.core_no_loop i] at allowed
        contradiction
      refine ⟨separate _ _ (fun eq=>ne (Sum.inl.inj (Sum.inr.inj eq))),?_⟩
      exact p.plant.input.avoids i j allowed
    · exact ⟨separate _ _ (by intro h;cases h),
        (Bool.or_eq_false_iff.mp p.trailer.connectors.1).1⟩
  · by_cases cut:k=p.trailer.chosen
    · subst k
      have eq:b=exit:=(if_pos rfl).mp arc
      subst b
      exact ⟨separate _ _ (by intro h;cases h),
        (Bool.or_eq_false_iff.mp p.trailer.connectors.2).1⟩
    · have eq:b=trail (p.trailer.permutation.val k):=(if_neg cut).mp arc
      subst b
      have many:1<Fintype.card (Fin p.trailer.selection.child.n):=by
        rw [Fintype.card_fin]
        have room:=p.trailer.room
        change 4*p.trailer.degree+1<p.trailer.selection.child.n at room
        omega
      letI:Nontrivial (Fin p.trailer.selection.child.n):=Fintype.one_lt_card_iff_nontrivial.mp many
      have ne:p.trailer.permutation.val k≠k:=
        p.trailer.permutation.property.apply_ne Set.nontrivial_univ (Set.mem_univ k)
      exact ⟨separate _ _ (fun eq=>ne (Sum.inr.inj (Sum.inr.inj eq)).symm),
        (Bool.or_eq_false_iff.mp (p.trailer.allowed k)).1⟩

end Planted
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Planted.counted
#print axioms Paper7.PermissionCoreOrdinary.Planted.safe
