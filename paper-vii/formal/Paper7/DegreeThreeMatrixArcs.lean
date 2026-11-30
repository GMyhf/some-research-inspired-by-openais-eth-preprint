import Paper7.DegreeThreeArcBanned
import Paper7.AlgebraBridgeOrdinaryTables

/-! The original arc set is read directly from the printed matrix,
independently of the compiler's temporary slot names. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.MatrixArcs
open PermissionSecretTour PermissionBridgeOrdinary PermissionRepairVertices Finset
open scoped Classical

def arcs (g:GraphFile):Finset (Arc (Fin g.n)):=univ.filter (fun a=>g.edge a.val.1 a.val.2=true)

theorem mem_arcs (g:GraphFile) (a:Arc (Fin g.n)):
    a∈arcs g ↔ g.edge a.val.1 a.val.2=true:=by simp only [arcs,mem_filter,mem_univ,true_and]

theorem exact_graph {E:Type} [Fintype E] (g:GraphFile) (G:Graph (Fin g.n) E)
    (loop:G.Loopless) (edges:∀x y,G.adjacent x y↔g.edge x y=true):
    arcs g=G.arcs loop:=by
  ext a
  rw [mem_arcs,G.mem_arcs,edges]

end Paper7.DegreeThreeHamiltonian.MatrixArcs
#print axioms Paper7.DegreeThreeHamiltonian.MatrixArcs.exact_graph
