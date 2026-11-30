import Paper7.DegreeThreePhysicalGraph
import Paper7.DegreeThreeArcDegree
import Paper7.GlobalParityHamiltonianHard

/-! The active named graph and its actual Boolean adjacency matrix
have exactly the same allowed successor permutations. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalGraph
open scoped Classical

theorem matrix_relation (G:PhysicalGraph) (x y:Fin G.N):
    G.allowed.edge x y=true ↔ G.graph.adjacent x y:=by
  change decide (∃e,G.active e=true ∧ G.src e=x ∧ G.dst e=y)=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨e,ha,hs,hd⟩
    exact ⟨⟨e,ha⟩,hs,hd⟩
  · rintro ⟨e,hs,hd⟩
    exact ⟨e.val,e.property,hs,hd⟩

def matrixCycles (G:PhysicalGraph):G.graph.Supported≃GlobalParityHamiltonianHard.Supported G.allowed.edge:=
  Equiv.subtypeEquiv (Equiv.refl _) (fun f=>by
    change (_ ∧ MatchingPermutation.Allowed _ _ f) ↔ (_ ∧ ∀x,G.allowed.edge x (f x)=true)
    apply and_congr Iff.rfl
    exact forall_congr' (fun x=>(G.matrix_relation x (f x)).symm))

def edgeSelections (G:PhysicalGraph):G.graph.Supported≃
    HamiltonianWitness.CycleSet (PermanentEncoding.src G.allowed.edge) (PermanentEncoding.dst G.allowed.edge):=
  G.matrixCycles.trans (GlobalParityHamiltonianHard.selections _).symm

end Paper7.DegreeThreeHamiltonian.PhysicalGraph
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.edgeSelections
