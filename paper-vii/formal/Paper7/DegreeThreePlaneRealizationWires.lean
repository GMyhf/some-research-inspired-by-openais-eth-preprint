import Paper7.DegreeThreePlaneRealizationInduction
import Paper7.DegreeThreePlaneCorridorOriginal

/-! The polygonal skeleton of the actual parsimonious graph is realized
from the original table. Every wire route is proved from its actual
column history, including the initial interval and the terminal interval. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross OuterSkeleton
def original_wires {n m:ℕ} (T:ExactTable n m) (live:T.Live):
    Mesh.Corridor.Wires (Occurrence.crossed T).net.G (Step T) Site.temporary:=
  finished (p:=⟨n,m,T⟩) (Paths.original ⟨n,m,T⟩) live
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.original_wires

