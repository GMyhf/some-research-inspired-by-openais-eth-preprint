import Paper7.AlgebraPermissionExposedSeatGroups
import Paper7.AlgebraPermissionExposedReturnedPins

/-! The physical core and complete-probe pin counts follow directly
from the source sizes, independently of all fixed polarities and of
any serialized list of local filler ports. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionExposedPinCount
open DefinitionalCNF CNFCloning SourceFormula SourceSeats ExposureSeats ExposedOrdinary SubdivisionSpin MeshRatio
  PermissionExposedGeometry PermissionExposedReturnedPins PermissionExposedRun
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (G:CNF V) (g:Geometry G) (pol:ExposureSeats.Units g.slot→Bool) (p:ℕ)
local notation "T" => PermissionUniversalWord.old G p
local notation "L" => packing (sideOwner G) g.slot g.good T pol
local notation "O" => groups (sideOwner G) g.l g.c g.slot g.good g.load T pol 0
local notation "D" => plan g.slot g.good (sideOwner G) T pol g.l g.c g.load 0 g.core
local notation "t" => prev (k G+2)

theorem local_exact:128*(Fintype.card (Position G)+Fintype.card (LocalPins G g pol p))=total G:=by
  let zero_:Fin 64:=0
  have slots:=PermissionExposedSeatGroups.count (sideOwner G) g.l g.c g.slot g.good g.load T pol 0 zero_
  rw [mass_eq] at slots
  have cols:=Fintype.card_congr (columns (sideOwner G) T pol L O (symbols 0)
    (PermissionUniversalStrandOwners.pos (k G)) t (printed 0) (PermissionUniversalStrandOwners.active _) D zero_)
  have edge:=Fintype.card_congr (coreEdge (sideOwner G) T pol L O t D)
  rw [Fintype.card_sum] at cols
  change Fintype.card (Position G)=Fintype.card (Hard (sideOwner G) T pol L O t D zero_) at edge
  change Fintype.card (Hard (sideOwner G) T pol L O t D zero_)+Fintype.card (LocalPins G g pol p)=_ at cols
  rw [←edge] at cols
  change 64*(Fintype.card (Owned L O zero_)*2)=total G at slots
  omega

theorem global_exact:2*(Fintype.card (Position G)+Fintype.card (ExposureSeats.Units g.slot))=total G:=by
  have all_:=PermissionExposedFile.padding G g
  rw [mass_eq] at all_
  change 2*Fintype.card (ExposureSeats.Units g.slot)+2*Fintype.card (Position G)=total G at all_
  omega

theorem measured :
    Fintype.card (LocalPins G g pol p)=total G/128-Fintype.card (Position G) ∧
    Fintype.card (ExposureSeats.Units g.slot)=total G/2-Fintype.card (Position G):=by
  have a:=local_exact G g pol p;have b:=global_exact G g;omega

#print axioms local_exact
#print axioms measured
end Paper7.PermissionExposedPinCount
