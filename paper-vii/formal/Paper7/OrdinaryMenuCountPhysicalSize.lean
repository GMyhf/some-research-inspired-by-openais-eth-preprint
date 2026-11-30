import Paper7.OrdinaryMenuCountIncidence
import Paper7.OrdinaryMenuOrdinalObservations

/-! Actual clause-and-variable size of the enumerated signed padding
and the exact full-mode truncation on a source packing. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.CountSchedule
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula SourceSeats NativeNetwork NativePackets
open OrdinaryMenuPublic OrdinaryMenuCore.Padded
open scoped Classical BigOperators
variable {X : Type} [Fintype X] [DecidableEq X] (F : CNF X)

omit [DecidableEq X] in
theorem large_level (n : ℕ) (many : 2^(SourceSchedule.cutoff 3)≤n) (low : n≤size F) :
    SourceSchedule.cutoff 3≤level F := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  apply (many.trans low).trans
  apply (show size F≤64*(size F+Fintype.card (Position F×Bool)+2) by omega).trans
  exact Nat.le_pow_clog (by decide) _

variable (vars : Order X) (ports : Order (Position F)) (big : SourceSchedule.cutoff 3≤level F)
  (deg : ∀v, occurrences F v≤3) (wid : ∀c∈F,c.length≤3)
local notation "l" => NamedD.oldLabel F vars ports (dim F)
local notation "c" => NamedD.subdivisionLabel F vars ports (dim F)
include big deg wid in
theorem actual_size {k : ℕ} (name : Fin k≃Additional (h:=batches F) F l c) :
    size (X:=X⊕Fin k) (OrdinaryMenuCore.Padded.host (X:=X) (k:=k) F
      (OrdinaryMenuCore.Padded.fixed (a:=dim F) (r:=64) (h:=batches F) F l c name))=addedSize (X:=X) F := by
  let tensors : OrdinaryMenu.Tensors (sideOwner F) ℤ := fun _ _=>0
  let chart:=OrdinaryMenuPublic.packed (sideOwner F) l c tensors ports (active F big).1
    (fits F big vars ports deg wid)
  have eq_:=literal_wires F l c tensors name chart
  change 2*lengthSum _=Observations.mass (dim F) (batches F) at eq_
  have attained:Observations.mass (dim F) (batches F)=3*2^(level F-2):=
    OrdinaryMenu.printed_wires (level F) (dim F) (active F big).2 (active F big).1
  rw [attained] at eq_
  rw [literal_count] at eq_
  have ports_:=PhysicalCells.positions F
  unfold addedSize PermissionUniversalSchedule.padded PermissionUniversalSchedule.mass size
  rw [Fintype.card_sum,Fintype.card_fin,OrdinaryMenuCore.Padded.rows]
  omega

theorem full_groups (a h : ℕ) (ha : 0<a) :
    64*(Observations.mass a h/(16*64))=Observations.mass a h/16 :=
  MarkedSeats.whole_exponent (OrdinaryMenuPublic.halves (h:=h) ha) ⟨0,ha⟩
    (by decide : 0<64) rfl (OrdinaryMenu.marker_balance a h ha)

end Paper7.OrdinaryMenuThreshold.CountSchedule
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.actual_size
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.large_level
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.full_groups
