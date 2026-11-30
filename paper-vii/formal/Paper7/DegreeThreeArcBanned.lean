import Paper7.DegreeThreeArcDegree
import Paper7.AlgebraPermissionRepairVertices

/-! Identify the exact original finite-arc predicate used by the
planted-core theorem with adjacency of the actual loopless graph. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Graph
open PermissionSecretTour PermissionRepairVertices Finset
open scoped Classical
variable {V E:Type} [Fintype E]

theorem banned_arcs (G:Graph V E) (loop:G.Loopless) (x y:V):
    banned (G.arcs loop) x y ↔ G.adjacent x y:=by
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨e,hs,hd⟩:=(G.mem_arcs loop a).mp ha
    exact ⟨e,hs.trans (congrArg Prod.fst eq),hd.trans (congrArg Prod.snd eq)⟩
  · rintro ⟨e,hs,hd⟩
    refine ⟨G.arc loop e,mem_image.mpr ⟨e,mem_univ _,rfl⟩,?_⟩
    exact Prod.ext hs hd

end Paper7.DegreeThreeHamiltonian.Graph
#print axioms Paper7.DegreeThreeHamiltonian.Graph.banned_arcs
