import Paper7.DegreeThreePlaneCorridorOriginal
import Paper7.DegreeThreePlaneRealizationInduction

/-! Every edge of the actual scheduled crossing graph has its directed
seam-only route, with no externally supplied corridor certificate. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths

def graph (p:PlaneCross.Address.Input) (live:p.T.Live):
    Mesh.Corridor.Wires (PlaneCross.Occurrence.crossed p.T).net.G (Step p.T) Site.temporary:=
  Realization.finished (original p) live

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.graph
