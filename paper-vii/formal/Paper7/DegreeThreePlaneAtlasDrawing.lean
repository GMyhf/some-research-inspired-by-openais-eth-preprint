import Paper7.DegreeThreePlaneAtlasRoutes
import Paper7.DegreeThreePlaneAtlasDegree
import Paper7.DegreeThreePlaneOuterPermanent
import Paper7.DegreeThreePlaneDrawingOriginalEmpty
import Paper7.DegreeThreePlaneRealizationWires

/-! Global polygonal drawing of the named output graph. Every crossing
gadget, outer attachment, and fixed edge is routed in a single real
segment mesh. Temporary points become private bends of their edge. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh PlaneCross
variable {n m : ℕ} (T : ExactTable n m) (live : T.Live)

def wires (hm : 0 < m) :
    Corridor.Wires (Occurrence.crossed T).net.G (Adj T) (temp T) := by
  let W := Realization.original_wires T live
  exact {
    vertex := W.vertex.trans (embedding T live)
    permanent := fun v h => W.permanent v ((classified T live _).mp h)
    path := fun e => (path_route T live hm (W.path e)).some }

def drawing (hm : 0 < m) : Drawing (Occurrence.crossed T).net.G :=
  (wires T live hm).usedDrawing (Occurrence.simple T live)
    (Degree.incoming T) (Degree.outgoing T) ⟨position T, injective T⟩
    (A := (Frame.sheet T).mesh)
    (fun v => visible T live _ ((Realization.original_wires T live).permanent v))
    (fun _ _ h => placed T h)

include live in
theorem planar : Planar (Occurrence.crossed T).net.G := by
  cases m with
  | zero => exact EmptySource.original T live
  | succ m => exact ⟨drawing T live (Nat.zero_lt_succ m)⟩

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.drawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.planar
