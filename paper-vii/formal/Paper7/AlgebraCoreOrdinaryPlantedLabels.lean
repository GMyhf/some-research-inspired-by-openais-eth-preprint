import Paper7.AlgebraCoreOrdinaryPlantedGraph
import Paper7.AlgebraCoreOrdinaryImageEdges

/-! The physically printed planted graph is a relabeling of the
original entry/core/trailer/exit gadget. Its labels form a bijection
onto the fixed arena, including all otherwise unused vertices. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary PermissionPlantedOrder
open scoped Classical

namespace Planted
abbrev Nodes (p:Planted):=Node (Fin p.core.n) (Fin p.trailer.selection.child.n)
def label (p:Planted):p.Nodes→Fin p.plant.input.host.n:=
  ImageEdges.label p.first p.last p.image p.trailer.number

theorem tail_mem (p:Planted) (j:Fin p.trailer.selection.child.n):
    p.trailer.number j∈p.plant.input.remainder:=by
  have h:=Subset.numbered_mem p.trailer.selection.mask.members j
  exact p.plant.input.residual_members ▸ h

theorem tail_first (p:Planted) (j:Fin p.trailer.selection.child.n):p.trailer.number j≠p.first:=by
  intro eq
  exact (mem_sdiff.mp (p.tail_mem j)).2 (mem_union_left _ (mem_insert.mpr (Or.inl eq)))
theorem tail_last (p:Planted) (j:Fin p.trailer.selection.child.n):p.trailer.number j≠p.last:=by
  intro eq
  exact (mem_sdiff.mp (p.tail_mem j)).2 (mem_union_left _ (mem_insert.mpr (Or.inr (mem_singleton.mpr eq))))
theorem tail_core (p:Planted) (j:Fin p.trailer.selection.child.n) (x:Fin p.core.n):
    p.trailer.number j≠p.image x:=by
  intro eq
  exact (mem_sdiff.mp (p.tail_mem j)).2 (mem_union_right _ (mem_map.mpr ⟨x,mem_univ _,eq.symm⟩))

theorem label_injective (p:Planted) (different:p.first≠p.last):Function.Injective p.label:=by
  rintro (a|(x|u)) (b|(y|v)) eq
  · cases a <;>cases b
    · rfl
    · exact (different eq).elim
    · exact (different eq.symm).elim
    · rfl
  · cases a
    · exact ((p.plant.input.placed y).2.1 eq.symm).elim
    · exact ((p.plant.input.placed y).2.2.1 eq.symm).elim
  · cases a
    · exact (p.tail_first v eq.symm).elim
    · exact (p.tail_last v eq.symm).elim
  · cases b
    · exact ((p.plant.input.placed x).2.1 eq).elim
    · exact ((p.plant.input.placed x).2.2.1 eq).elim
  · exact congrArg PermissionPlantedOrder.core (p.image.injective eq)
  · exact (p.tail_core v x eq.symm).elim
  · cases b
    · exact (p.tail_first u eq).elim
    · exact (p.tail_last u eq).elim
  · exact (p.tail_core u y eq).elim
  · exact congrArg trail (p.trailer.number.injective eq)

theorem label_mem (p:Planted) (a:p.Nodes):p.label a∈p.plant.input.arena:=by
  rcases a with b|(x|j)
  · cases b
    · exact p.plant.input.first_inside
    · exact p.plant.last_inside
  · exact (p.plant.input.placed x).1
  · exact (mem_sdiff.mp (p.tail_mem j)).1

theorem label_onto (p:Planted) (v:Fin p.plant.input.host.n) (hv:v∈p.plant.input.arena):
    ∃a:p.Nodes,p.label a=v:=by
  by_cases a:v=p.first
  · exact ⟨entry,a.symm⟩
  by_cases b:v=p.last
  · exact ⟨exit,b.symm⟩
  by_cases c:∃x,p.image x=v
  · obtain ⟨x,hx⟩:=c
    exact ⟨PermissionPlantedOrder.core x,hx⟩
  have rest:v∈p.plant.input.remainder:=by
    refine mem_sdiff.mpr ⟨hv,?_⟩
    intro inside
    rcases mem_union.mp inside with ends|used
    · rcases mem_insert.mp ends with h|h
      · exact a h
      · exact b (mem_singleton.mp h)
    · obtain ⟨x,_,hx⟩:=mem_map.mp used
      exact c ⟨x,hx⟩
  have masked:v∈p.trailer.selection.mask.members:=p.plant.input.residual_members.symm ▸ rest
  obtain ⟨j,hj⟩:=Subset.every p.trailer.selection.mask.members masked
  exact ⟨trail j,hj⟩

def labels (p:Planted) (different:p.first≠p.last):p.Nodes≃p.plant.input.arena:=
  Equiv.ofBijective (fun a=>⟨p.label a,p.label_mem a⟩) ⟨
    fun _ _ h=>p.label_injective different (congrArg Subtype.val h),fun v=>by
      obtain ⟨a,ha⟩:=p.label_onto v.val v.property
      exact ⟨a,Subtype.ext ha⟩⟩

theorem graph_lifted (p:Planted) (x y:Fin p.plant.input.host.n):
    p.graph.edge x y=true↔∃a b:p.Nodes,p.label a=x ∧ p.label b=y ∧
      PermissionPlantedCut.edges (fun i j=>p.core.edge i j=true) p.start p.plant.finish
        p.trailer.permutation p.trailer.chosen a b:=by
  rw [show (∃a b:p.Nodes,p.label a=x ∧ p.label b=y ∧
      PermissionPlantedCut.edges (fun i j=>p.core.edge i j=true) p.start p.plant.finish
        p.trailer.permutation p.trailer.chosen a b) ↔ _ from
    ImageEdges.expanded (fun i j=>p.core.edge i j=true) p.start p.plant.finish
      p.trailer.permutation p.trailer.chosen p.first p.last p.image p.trailer.number x y]
  simp only [graph,Bool.or_eq_true,decide_eq_true_eq,or_assoc,intoCore,fromCore,intoTail,fromTail]

theorem graph_at (p:Planted) (different:p.first≠p.last) (a b:p.Nodes):
    p.graph.edge (p.label a) (p.label b)=true↔
      PermissionPlantedCut.edges (fun i j=>p.core.edge i j=true) p.start p.plant.finish
        p.trailer.permutation p.trailer.chosen a b:=by
  rw [p.graph_lifted]
  exact ImageEdges.at_labels (fun i j=>p.core.edge i j=true) p.start p.plant.finish
    p.trailer.permutation p.trailer.chosen p.first p.last p.image p.trailer.number
    (p.label_injective different) a b

end Planted
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Planted.labels
#print axioms Paper7.PermissionCoreOrdinary.Planted.graph_at
