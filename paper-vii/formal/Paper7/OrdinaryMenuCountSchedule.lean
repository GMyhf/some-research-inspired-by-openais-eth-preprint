import Paper7.OrdinaryMenuPaddedDSource
import Paper7.OrdinaryMenuPaddedSize
import Paper7.AlgebraRealMenu
import Paper7.OrdinaryMenuThresholdSize

/-! The linear-size ordinary signed padding on the original enumerated
graph. Its class capacity follows from the deterministic collision bound
on the actual named wires, including disconnected components. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.CountSchedule
open DefinitionalCNF CNFCloning SourceFormula OrdinaryMenuPublic SourceHost SourceFilling
open SourceSeats OrdinaryPermissions OrdinaryMenuCore.Padded
open scoped Classical
variable {X : Type} [Fintype X] (F : CNF X)
def size (F : CNF X) := Fintype.card X+F.length
def level := SourceSchedule.level (size F) (Fintype.card (Position F × Bool))
abbrev dim := SourceSchedule.bits (level F)
abbrev batches := OrdinaryMenu.batches (level F) (dim F)
abbrev quarter := OrdinaryMenu.baselineQuarter (dim F) (batches F)
variable (big : SourceSchedule.cutoff 3 ≤ level F)
include big in
theorem active : 0<dim F ∧ 15*dim F+4≤level F := by
  unfold SourceSchedule.cutoff at big
  unfold dim SourceSchedule.bits
  omega

theorem cell_count (vars : Order X) (ports : Order (Position F)) (r c : Word (dim F) 64) :
    SourceUnions.size (NamedD.fullCell F vars ports (dim F)) (r,c) =
      oldLoad (sideOwner F) (NamedD.oldLabel F vars ports (dim F))
        (NamedD.subdivisionLabel F vars ports (dim F)) r c := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun _ => Prod.ext_iff)

include big in
theorem fits [DecidableEq X] (vars : Order X) (ports : Order (Position F))
    (degree_ : ∀x,occurrences F x≤3) (width_ : ∀c∈F,c.length≤3)
    (r c : Word (dim F) 64) :
    adjust (oldLoad (sideOwner F) (NamedD.oldLabel F vars ports (dim F))
      (NamedD.subdivisionLabel F vars ports (dim F)) r c) ≤ height (dim F) (quarter F) := by
  have sys := active F big
  have cells : Fintype.card ((Fin (dim F)→Fin 64)×(Fin (dim F)→Fin 64))
      = SourceSchedule.classes (level F) := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,SourceSchedule.classes,←pow_add]
    congr 1
    change dim F+dim F=2*dim F
    omega
  have halves : SourceSchedule.height (level F)=2*height (dim F) (quarter F) := by
    have exponent : level F-4-13*dim F=1+((level F-(15*dim F+4))+(2*dim F-1)) := by omega
    change 3*2^(level F-4-13*dim F)*4*2^(dim F)=
      2*((3*2^(level F-(15*dim F+4))*2^(2*dim F-1))*4*2^(dim F))
    rw [exponent,pow_add,pow_add]
    ring
  have error := NamedD.collision F vars ports (dim F) degree_ width_ (r,c)
  rw [cell_count F vars ports r c,cells] at error
  have scarce := SourceLabels.small_class
    (show 0<SourceSchedule.classes (level F) by unfold SourceSchedule.classes; positivity)
    error (SourceSchedule.density big) (SourceSchedule.sparse big)
  change 16*oldLoad (sideOwner F) (NamedD.oldLabel F vars ports (dim F))
    (NamedD.subdivisionLabel F vars ports (dim F)) r c < SourceSchedule.height (level F) at scarce
  rw [halves] at scarce
  unfold adjust
  split <;> omega

def addedSize := PermissionUniversalSchedule.padded (level F) (size F) (Fintype.card (Position F))
theorem linear (width_ : ∀c∈F,c.length≤3) :
    size F≤addedSize F ∧ addedSize F≤673*(size F+1) := by
  have ports := PhysicalCells.positions F
  have cap := PhysicalCells.lengths F 3 width_
  have clock : level F=PermissionUniversalSchedule.depth (size F) (Fintype.card (Position F)) := by
    simp only [level,SourceSchedule.level,PermissionUniversalSchedule.depth,PermissionUniversalSchedule.input,
      Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]
  have upper := OrdinaryMenuCore.Padded.linear_size (size F) (Fintype.card (Position F))
  have lower := SourceSchedule.volume (size F) (Fintype.card (Position F × Bool))
  change 48*(size F+Fintype.card (Position F×Bool)+2)≤PermissionUniversalSchedule.mass (level F) at lower
  rw [Fintype.card_prod,Fintype.card_bool] at lower
  rw [←clock] at upper
  have rows : F.length≤size F := Nat.le_add_left _ _
  unfold addedSize PermissionUniversalSchedule.padded
  omega

theorem comparator_size (n : ℕ) :
    n≤addedSize (formula (fun _:Fin n=>false)) ∧
    addedSize (formula (fun _:Fin n=>false))≤370823*(n+1) := by
  let f:=formula (fun _:Fin n=>false)
  have stage_ := OrdinaryMenuThreshold.linear_size (fun _:Fin n=>false)
  have measure := linear f (width _)
  change n≤f.length ∧ f.length+_≤550*(n+1) at stage_
  change size f≤_ ∧ _≤673*(size f+1) at measure
  unfold size at measure
  change n≤addedSize f ∧ addedSize f≤370823*(n+1)
  omega

end Paper7.OrdinaryMenuThreshold.CountSchedule
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.fits
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.comparator_size
