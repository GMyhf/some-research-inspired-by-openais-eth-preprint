import Paper7.AlgebraPermissionExposedPostFile
import Paper7.AlgebraPermissionExposedCompactRank
import Paper7.AlgebraPermissionExposedReturnedSource

/-! Apply the single original-file postprocessor to the exact words
from the actual chronological nonreflected layouts. All dimension
changes preserve the three original public coordinates literally. -/
set_option maxHeartbeats 1800000
namespace Paper7.PermissionExposedOrderedReplies
open DefinitionalCNF CNFCloning PermissionTransferRank PermissionExposedUsed
  PermissionExposedOriginal PermissionTransferResponse PermissionExposedGeometry
  PermissionExposedOrderedPath PermissionExposedReturnedPins
  CircuitLanguages ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable

variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)
local notation "G" => trimmed F
def index_ (u:Sample h):Sample (Fintype.card (Position G)):=
  let f:=Fin.cast (congrArg (·+1) (PermissionExposedOriginalBudget.same_count F).symm)
  (f u.1,f u.2.1,f u.2.2)
theorem same (u:Sample h):integer (index_ F u)=integer u:=rfl

def query_ (u:Sample h):=PermissionExposedOrderedPath.actual G (path G (index_ F u))
noncomputable def geometry_ (small:∀a,Fintype.card (Fiber F a)≤3) (three:∀C∈F,C.length≤3) (u:Sample h):Geometry (query_ F u):=
  PermissionExposedOrderedPath.layout G (PermissionExposedCompactRank.ids F) _ (path G (index_ F u))
    (fun a=>(degree F a).le.trans (small a.val)) (PermissionExposedUsed.width F three)

noncomputable def response (u:Sample h) (g:Geometry (query_ F u)) (pol:ExposureSeats.Units g.slot→Bool) (j p H dt:ℕ):ℤ:=
  PermissionExposedRun.value (query_ F u) g pol j p H dt
theorem reading (u:Sample h) (g:Geometry (query_ F u)) (pol:ExposureSeats.Units g.slot→Bool) (j p H dt:ℕ):
    response F u g pol j p H dt=PermissionUniversalSoft.soft (PermissionUniversalSoft.formula G) (integer u):=
  (PermissionExposedOrderedPath.at_point G (index_ F u) g pol (PermissionExposedUsed.used F) j p H dt).trans
    (congrArg _ (same F u))

theorem original:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃A d:ℕ,
    Preparation.PrintsWithin D out f (fun l=>A*(l+1)^d) ∧
    ∀(n:ℕ) (H:CNF (Fin n)) (small:∀a,Fintype.card (Fiber H a)≤3) (three:∀C∈H,C.length≤3)
      (pol:∀u:Sample (Fintype.card (Position H)),ExposureSeats.Units (geometry_ H small three u).slot→Bool)
      (j p P dt:ℕ),PermissionExposedPostFile.read f H (fun u=>response H u (geometry_ H small three u) (pol u) j p P dt)=
        BitStream.low (n+1) (PermissionExposedModelCount.source H) []:=by
  obtain ⟨D,out,f,A,d,print_,run⟩:=PermissionExposedPostFile.ordinary
  refine ⟨D,out,f,A,d,print_,?_⟩
  intro n H small three pol j p P dt
  exact run n H three _ (fun u=>reading H u (geometry_ H small three u) (pol u) j p P dt)

#print axioms original
end Paper7.PermissionExposedOrderedReplies
