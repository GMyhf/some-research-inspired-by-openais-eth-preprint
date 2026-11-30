import Paper7.OrdinaryMenuPublicBase
import Paper7.FinitePrecisionMenuRecovery
/-! The actual ordinal-matched common placement realizes the signed
linear construction simultaneously for all mode demands and all old
tensor assignments. The completed scalar uses the same directory. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open SourceSeats SourceFilling SourceHost NativeNetwork NativePackets ModeLabels MarkerBatch NativeShadow NativeMesh
open scoped Classical BigOperators
variable {a h u:ℕ} {U V A S:Type} [Fintype U] [Fintype V] [CommRing A] [CommRing S]
  (own:U×Bool→V) (l:V→Word a 64) (c:U→Word a 64) (T:OrdinaryMenu.Tensors own A)
  (names:Order U) (ha:0<a) (fit:∀i j,adjust (oldLoad own l c i j)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
local notation "q" => halves (h:=h) ha
local notation "N" => OrdinaryMenu.baseline (h:=h) own l c T
local notation "E" => base own l c fit names
local notation "L" => row own l c (SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
local notation "C" => colWord own l c (SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
local notation "lab" => base_cell own l c fit names
abbrev packed:=MarkedSeats.packed q N E
abbrev owners (i:Fin a):=MarkedSeats.ownership q N E L C lab i
local notation "F" => packed own l c T names ha fit
local notation "O" => owners own l c T names ha fit
theorem group {j:ℕ} (i:Fin a) (t:FinitePrecision.Word (a+1)) (z:A) (φ:TruncatedProbeMenu.Base→+*A)
    (active:Active i.val t) (β:SelectedRows.Address (symbols (r:=64) (b:=2*OrdinaryMenu.baselineQuarter a h) i) i.val j) (g:Fin 64):
    (2:A)^(NativePackets.wires (F).P/(16*64))∣contraction (SelectedRecurrence.childNet (symbols i) i.isLt t z F (O i) β g):=
  MarkedSeats.linear_return q N E L C lab rfl (OrdinaryMenu.marker_balance a h ha) i t z φ active β g
theorem completed (i:Fin a) (t:FinitePrecision.Word (a+1)) (z:A) (φ:TruncatedProbeMenu.Base→+*A) (active:Active i.val t):
    (2:A)^(NativePackets.wires (F).P/16)∣deformation (F).P (leftValue F) (rightValue F) (weights (F).P t z):=
  MarkedSeats.integral_probe q N E L C lab rfl (OrdinaryMenu.marker_balance a h ha) (by decide) i t z φ active

end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.group
#print axioms Paper7.OrdinaryMenuPublic.completed
