import Paper7.OrdinaryMenuCountSchedule
import Paper7.AlgebraPermissionUniversalAugmentedDegree

/-! The deterministic named chooser on an arbitrary bounded-occurrence
width-three source meets the original positive-only full-height bound.
Both the padding level and the exponent count use the actual input. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Schedule
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula SourceSeats SourceHost
open OrdinaryMenuCore.Padded OrdinaryMenuThreshold.CountSchedule
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] (F : CNF X) (vars : Order X) (ports : Order (Position F))
  (D : ℕ) (largeDegree : 3≤D) (occ : ∀x,occurrences F x≤D) (wid : ∀c∈F,c.length≤3)
local notation "a" => dim F
local notation "k" => level F
local notation "L" => NamedD.oldLabel F vars ports a
local notation "C" => NamedD.subdivisionLabel F vars ports a

include largeDegree occ wid in
omit [Fintype X] in
theorem sides (v : Nodes F) : Fintype.card {p:Position F×Bool//sideOwner F p=v}≤D := by
  rcases v with x|j
  · exact (Fintype.card_congr (PermissionUniversalAugmentedDegree.variableSide F x)).symm.trans_le
      ((NormalBarrier.CircuitOrdinary.occurrences_card F x).trans_le (occ x))
  · exact (Fintype.card_congr (PermissionUniversalAugmentedDegree.clauseSide F j)).symm.trans_le
      ((Fintype.card_fin _).trans_le ((wid _ (List.getElem_mem ..)).trans largeDegree))

include largeDegree occ wid in
theorem scarcity (big : SourceSchedule.cutoff D≤k) (r c : Word a 64) :
    16*oldLoad (sideOwner F) L C r c<SourceSchedule.height k := by
  have left (v : Fin (NamedD.nodes F vars).n) :
      Fintype.card {j:Fin (NamedD.edges ports).n//NamedD.left F vars ports j=v}≤D := by
    let e := (NamedD.edges ports).name.subtypeEquiv (p:=fun j=>NamedD.left F vars ports j=v)
      (q:=fun p:Position F×Bool=>sideOwner F p=(NamedD.nodes F vars).name v) (fun j=>by
        change (NamedD.nodes F vars).name.symm (sideOwner F ((NamedD.edges ports).name j))=v ↔ _
        constructor
        · intro h;simpa only [Equiv.apply_symm_apply] using congrArg (NamedD.nodes F vars).name h
        · intro h;simpa only [Equiv.symm_apply_apply] using congrArg (NamedD.nodes F vars).name.symm h)
    exact (Fintype.card_congr e).trans_le (sides F D largeDegree occ wid _)
  have err := NativeGraphLabels.original_collision (NamedD.left F vars ports) (NamedD.right F ports) D
    left (fun v=>(NamedD.right_degree F ports v).trans largeDegree) (r,c)
  have classes : NativePhysicalSlots.Packing.classes a=SourceSchedule.classes k := by
    change 64^a*64^a=64^(2*a)
    rw [two_mul,pow_add]
  rw [←NamedD.counted,cell_count,(NamedD.edges ports).length_eq,classes] at err
  exact SourceLabels.small_class (show 0<SourceSchedule.classes k by unfold SourceSchedule.classes;positivity)
    err (SourceSchedule.density big) (SourceSchedule.sparse big)

omit [DecidableEq X] in
theorem full_power (big : SourceSchedule.cutoff D≤k) :
    SourceSchedule.physical k/(4*2^a)=64^a*64^a*SourceSchedule.copies k := by
  rw [←SourceSchedule.actual_size (SourceSchedule.room big).2.1]
  have eq_ : SourceSchedule.classes k=64^a*64^a := by
    change 64^(2*a)=_;rw [two_mul,pow_add]
  rw [eq_,SourceSchedule.height]
  have factor : 64^a*64^a*(SourceSchedule.copies k*4*2^a)=
      (64^a*64^a*SourceSchedule.copies k)*(4*2^a) := by ring
  rw [factor,Nat.mul_div_cancel _ (by positivity)]

include largeDegree occ wid in
theorem actual_level (big : SourceSchedule.cutoff D≤k) :
    Nat.clog 2 (size F+2*Fintype.card (Added (sideOwner F) L C (SourceSchedule.height k)))=k :=
  SourceSchedule.real_level (sideOwner F) big L C (scarcity F vars ports D largeDegree occ wid big)

end Paper7.OrdinaryMenuPublic.Boundary.Schedule
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Schedule.scarcity
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Schedule.full_power
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Schedule.actual_level
