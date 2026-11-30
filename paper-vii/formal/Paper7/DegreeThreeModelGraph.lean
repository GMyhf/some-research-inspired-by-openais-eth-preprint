import Paper7.DegreeThreeConstraintModels
import Paper7.DegreeThreeBaseDegree

/-! The complete actual literal graph is loopless, simple and of total
incident degree at most three, and its tours count source models exactly. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.ExactTable
variable {n m:ℕ}

theorem hamiltonian_loopless (T:ExactTable n m):T.hamiltonian.G.Loopless:=
  (Base.wired n m).compile_loopless T.pairs Base.loopless

theorem hamiltonian_subcubic (T:ExactTable n m):T.hamiltonian.G.Subcubic:=
  (Base.wired n m).compile_subcubic T.pairs Base.loopless Base.subcubic

def permutationEquiv (T:ExactTable n m) (live:T.Live):T.Models≃T.hamiltonian.G.Supported:=
  T.modelTourEquiv.trans (T.hamiltonian.G.simple_equiv (T.hamiltonian_simple live))

theorem permutation_count (T:ExactTable n m) (live:T.Live):
    Nat.card T.Models=Nat.card T.hamiltonian.G.Supported:=Nat.card_congr (T.permutationEquiv live)

end Paper7.DegreeThreeHamiltonian.ExactTable
#print axioms Paper7.DegreeThreeHamiltonian.ExactTable.hamiltonian_subcubic
#print axioms Paper7.DegreeThreeHamiltonian.ExactTable.permutationEquiv
