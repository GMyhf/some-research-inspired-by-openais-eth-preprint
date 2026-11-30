import Paper7.DegreeThreePlaneAtlasFixedBase
import Paper7.DegreeThreePlaneOuterCentralRoutes
import Paper7.DegreeThreePlaneOuterClauseRoutes
import Paper7.DegreeThreePlaneOuterSubstitute

/-! Every step in the routed incidence skeleton is a nonempty path of
actual directed atlas segments whose interior points are temporary. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh
variable {n m : ℕ} (T : ExactTable n m) (live : T.Live)

theorem step_route (hm : 0 < m) {a b : Address T} (step : Step T a b) :
    Nonempty (Way T (assign T live a) (assign T live b)) := by
  cases step with
  | straight c row r free => exact ⟨Corridor.Path.one (straight_step T live c row r free)⟩
  | switch c lo room placed e => exact switch_step T live c lo room placed e
  | leftRail i r => exact ⟨Corridor.Path.one (left_rail T live i r)⟩
  | rightRail i r => exact right_rail T live i r
  | flank right i j =>
    cases right with
    | false => exact ⟨Corridor.Path.one (left_flank T i j)⟩
    | true => exact right_flank T i j
  | fixed e keep => exact Fixed.original T live hm e keep
  | varIn i start => exact ⟨variable_enter T live i start⟩
  | varNext i j adjacent same => exact ⟨variable_next T live i j adjacent same⟩
  | varOut i finish => exact ⟨variable_leave T live i finish⟩
  | clauseIn i => exact clause_enter T live i
  | clauseOut i => exact clause_leave T live i

theorem path_route (hm : 0 < m) {a b : Address T}
    (path : Corridor.Path (Step T) Site.temporary a b) :
    Nonempty (Way T (assign T live a) (assign T live b)) :=
  path.substitute (assign T live) (fun u => (classified T live u).mpr)
    (fun _ _ => step_route T live hm)

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.step_route
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.path_route
