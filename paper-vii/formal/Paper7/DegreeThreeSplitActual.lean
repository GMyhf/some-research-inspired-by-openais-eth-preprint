import Paper7.DegreeThreeSplitFile
import Paper7.DegreeThreeSplitAdjacency
import Paper7.DegreeThreeSplitStructure
import Paper7.DegreeThreeGraphRename
import Paper7.DegreeThreePhysicalAdjacency

/-! The printed split matrix is exactly the numbered split of every
active source edge, including the original zero and the new finish. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalSplit
open Equiv PermissionPathRelabel PermissionBridgeOrdinary
open scoped Classical

def input (G:PhysicalGraph) (pos:0<G.N):SplitFile.Input:=⟨G.allowed,pos⟩
def zero (G:PhysicalGraph) (pos:0<G.N):Fin G.N:=⟨0,pos⟩
def numbered (G:PhysicalGraph) (pos:0<G.N):Graph (Fin (G.N+1)) {e:Fin G.M//G.active e=true}:=
  (Split.graph G.graph (zero G pos)).rename finSumFinEquiv

theorem matrix (G:PhysicalGraph) (pos:0<G.N) (x y:Fin G.N⊕Fin 1):
    (SplitFile.output (input G pos)).edge (finSumFinEquiv x) (finSumFinEquiv y)=true ↔
      (Split.graph G.graph (zero G pos)).adjacent x y:=by
  rcases x with x|i
  · rcases y with y|j
    · change (SplitFile.output (input G pos)).edge x.castSucc y.castSucc=true ↔ _
      rw [SplitFile.old_old,Split.adjacent_old,Bool.and_eq_true,decide_eq_true_eq]
      change (y.val≠0 ∧ G.allowed.edge x y=true) ↔ _
      rw [G.matrix_relation]
      have same:y.val≠0 ↔ y≠zero G pos:=by
        change y.val≠(zero G pos).val ↔ y≠zero G pos
        exact not_congr Fin.val_inj
      rw [same,and_comm]
    · have h:j=0:=Subsingleton.elim _ _
      subst j
      change (SplitFile.output (input G pos)).edge x.castSucc (Fin.last G.N)=true ↔ _
      have edge:(SplitFile.output (input G pos)).edge x.castSucc (Fin.last G.N)=
          G.allowed.edge x (zero G pos):=SplitFile.old_finish (input G pos) x
      rw [edge,Split.adjacent_finish]
      exact G.matrix_relation x (zero G pos)
  · have h:i=0:=Subsingleton.elim _ _
    subst i
    change (SplitFile.output (input G pos)).edge (Fin.last G.N) (finSumFinEquiv y)=true ↔ _
    have edge:(SplitFile.output (input G pos)).edge (Fin.last G.N) (finSumFinEquiv y)=false:=
      SplitFile.finish_out (input G pos) (finSumFinEquiv y)
    rw [edge]
    exact iff_of_false (by decide) (Split.no_finish G.graph (zero G pos) y)

theorem numbered_adjacent (G:PhysicalGraph) (pos:0<G.N) (x y:Fin (G.N+1)):
    (numbered G pos).adjacent x y ↔
      (SplitFile.output (input G pos)).edge x y=true:=by
  obtain ⟨a,rfl⟩:=(finSumFinEquiv:Fin G.N⊕Fin 1≃Fin (G.N+1)).surjective x
  obtain ⟨b,rfl⟩:=(finSumFinEquiv:Fin G.N⊕Fin 1≃Fin (G.N+1)).surjective y
  refine Iff.trans ?_ (matrix G pos a b).symm
  change (∃e,finSumFinEquiv ((Split.graph G.graph (zero G pos)).src e)=finSumFinEquiv a ∧
    finSumFinEquiv ((Split.graph G.graph (zero G pos)).dst e)=finSumFinEquiv b) ↔ _
  change (∃e,finSumFinEquiv ((Split.graph G.graph (zero G pos)).src e)=finSumFinEquiv a ∧
    finSumFinEquiv ((Split.graph G.graph (zero G pos)).dst e)=finSumFinEquiv b) ↔
      ∃e,(Split.graph G.graph (zero G pos)).src e=a ∧ (Split.graph G.graph (zero G pos)).dst e=b
  simp only [finSumFinEquiv.injective.eq_iff]

def paths (G:PhysicalGraph) (pos:0<G.N):G.graph.Supported≃
    Endpoints (fun x y=>(SplitFile.output (input G pos)).edge x y=true)
      (finSumFinEquiv (.inl (zero G pos))) (Fin.last G.N):=
  (Split.cyclePathEquiv G.graph (zero G pos)).trans
    (PermissionPathRelabel.equiv finSumFinEquiv (.inl (zero G pos)) (.inr 0)
      (fun x y=>(matrix G pos x y).symm))

theorem loopless (G:PhysicalGraph) (pos:0<G.N) (h:G.graph.Loopless):
    (numbered G pos).Loopless:=
  (Split.graph G.graph (zero G pos)).rename_loopless finSumFinEquiv (Split.loopless G.graph _ h)

theorem subcubic (G:PhysicalGraph) (pos:0<G.N) (h:G.graph.Subcubic):
    (numbered G pos).Subcubic:=
  (Split.graph G.graph (zero G pos)).rename_subcubic finSumFinEquiv (Split.subcubic G.graph _ h)

end Paper7.DegreeThreeHamiltonian.PhysicalSplit
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalSplit.paths
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalSplit.subcubic
