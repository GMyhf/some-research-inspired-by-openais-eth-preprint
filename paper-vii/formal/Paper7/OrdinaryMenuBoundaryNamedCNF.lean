import Paper7.OrdinaryMenuBoundaryOriginal
import Paper7.OrdinaryMenuPositiveLiteralPorts
import Paper7.OrdinaryMenuLiteralSignedSize
import Paper7.OrdinaryMenuCountAcquisition

/-! All-positive boundary padding in the ordinary CNF file. Each fresh
unit has the ordinal chosen by the original public class-count printer.
All old signs can vary together on the same physical half-wire names. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
open SourceSeats SourceHost SourceFormula CNFCloning OrdinaryPermissions DefinitionalCNF
open OrdinaryMenuThreshold.CountSchedule OrdinaryMenuCore.Padded NativeNetwork NativePackets NativeRename
open ModeLabels
open scoped Classical BigOperators
set_option maxHeartbeats 500000
attribute [local irreducible] NamedD.oldLabel NamedD.subdivisionLabel Boundary.placement
variable {X R:Type} [Fintype X] [DecidableEq X] [CommRing R] (s:Source X)
abbrev addedOrder : Order (Added (sideOwner s.F) s.rows s.cols (SourceSeats.height s.dim_ s.copies_)):=
  (⟨s.dim_,64,oldLoad (sideOwner s.F) s.rows s.cols,SourceSeats.height s.dim_ s.copies_⟩:FillFiles.Data).added
abbrev originalFile (G:CNF X):CNF (X⊕Fin s.addedOrder.n):=
  OrdinaryMenuCore.Padded.host G (fun _:Fin s.addedOrder.n=>true)
variable (G:CNF X) (eq_:incidences s.F=incidences G)
include eq_ in
theorem original_incidence:incidences (s.originalFile s.F)=incidences (s.originalFile G):=
  OrdinaryMenuThreshold.joined_shape eq_ rfl
theorem original_models:Nat.card (OrdinaryMenuThreshold.Model (s.originalFile G))=
    Nat.card (OrdinaryMenuThreshold.Model G):=
  OrdinaryMenuCore.Padded.value G (fun _:Fin s.addedOrder.n=>true)
include eq_ in
theorem original_size:size (s.originalFile G)=size s.F+2*s.addedOrder.n:=by
  have same:=signed_size eq_ (fun _:Fin s.addedOrder.n=>true) (fun _:Fin s.addedOrder.n=>true)
  apply same.trans
  simp only [size,OrdinaryMenuCore.Padded.rows,Fintype.card_sum,Fintype.card_fin]
  omega
include eq_ in
theorem original_clock:Nat.clog 2 (size (s.originalFile G))=s.level_:=by
  rw [s.original_size G eq_,s.addedOrder.length_eq]
  exact Boundary.Schedule.actual_level s.F s.vars s.ports s.D s.wide s.occ s.wid s.big
abbrev oldTables:=OrdinaryMenuPermission.signed (A:=R) s.F G
abbrev physicalNet:=LiteralPorts.positiveFile (R:=R) (k:=s.addedOrder.n) s.F G
def originalIso:Iso (s.network (s.oldTables (R:=R) G)) (s.physicalNet (R:=R) G):=
  LiteralPorts.positiveActual s.F G s.rows s.cols (SourceSeats.height s.dim_ s.copies_) s.addedOrder.name eq_
abbrev originalPacking:=transport (s.originalIso (R:=R) G eq_) (s.chart (s.oldTables (R:=R) G))
abbrev originalOwner (i:Fin s.dim_):=NativeRename.owners (s.originalIso (R:=R) G eq_) (s.chart (s.oldTables (R:=R) G))
  (s.owned (s.oldTables (R:=R) G) i)
variable (φ:TruncatedProbeMenu.Base→+*R) (i:Fin s.dim_) (t:FinitePrecision.Word (s.dim_+1)) (live:Active i.val t)
abbrev actualChild {j:ℕ} (z:R) (β:SelectedRows.Address (symbols (r:=64) (b:=s.copies_) i) i.val j) (g:Fin 64):=
  contraction (SelectedRecurrence.childNet (symbols (r:=64) (b:=s.copies_) i) i.isLt t z
    (s.originalPacking G eq_) (s.originalOwner G eq_ i) β g)
abbrev actualProbe (z:R):=deformation (s.originalPacking (R:=R) G eq_).P
  (leftValue (s.originalPacking G eq_)) (rightValue (s.originalPacking G eq_))
  (weights (s.originalPacking G eq_).P t z)
theorem actual_child_eq {j:ℕ} (z:R) (β:SelectedRows.Address (symbols (r:=64) (b:=s.copies_) i) i.val j) (g:Fin 64):
    s.actualChild G eq_ i t z β g=contraction (SelectedRecurrence.childNet (symbols i) i.isLt t z
      (s.chart (s.oldTables G)) (s.owned (s.oldTables G) i) β g):=
  NativeRename.returns (s.originalIso G eq_) (s.chart (s.oldTables G)) (s.owned (s.oldTables G) i)
    (symbols i) i.isLt t z β g
include φ live in
theorem physical_group {j:ℕ} (z:R) (β:SelectedRows.Address (symbols (r:=64) (b:=s.copies_) i) i.val j) (g:Fin 64):
    (2:R)^(SourceSchedule.physical s.level_/(4*64^2*2^s.dim_))∣s.actualChild G eq_ i t z β g:=by
  rw [s.actual_child_eq]
  exact Scheduled.group s (s.oldTables G) φ i t live z β g
include φ live in
theorem product_prefix {j e:ℕ} (z:R) (modes:Fin e→SelectedRows.Address (symbols (r:=64) (b:=s.copies_) i) i.val j)
    (terms:Finset (Fin e)) (gs:Finset (Fin 64)):
    (2:R)^(gs.card*(SourceSchedule.physical s.level_/(4*64^2*2^s.dim_)))∣
      ∑m∈terms,∏g∈gs,s.actualChild G eq_ i t z (modes m) g:=by
  apply Finset.dvd_sum
  intro m _
  rw [show gs.card*(SourceSchedule.physical s.level_/(4*64^2*2^s.dim_))=
      ∑_g∈gs,(SourceSchedule.physical s.level_/(4*64^2*2^s.dim_)) by simp,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun g _=>s.physical_group G eq_ φ i t live z (modes m) g)
include φ live in
theorem complete_modes {j e:ℕ} (z:R) (modes:Fin e→SelectedRows.Address (symbols (r:=64) (b:=s.copies_) i) i.val j)
    (terms:Finset (Fin e)):(2:R)^(SourceSchedule.physical s.level_/(4*2^s.dim_))∣
      ∑m∈terms,∏g,s.actualChild G eq_ i t z (modes m) g:=by
  rw [Boundary.Schedule.full_power s.F s.D s.big]
  apply Finset.dvd_sum
  intro m _
  simp only [s.actual_child_eq]
  exact SourceSeats.product_power (s.network (s.oldTables G)) (s.numbering (s.oldTables G)) (s.rowWord (s.oldTables G))
    (s.colWord (s.oldTables G)) (s.labels (s.oldTables G)) (s.positive (s.oldTables G)) φ i t live z (modes m)
include φ live in
theorem physical_probe (z:R):(2:R)^(SourceSchedule.physical s.level_/(4*2^s.dim_))∣s.actualProbe G eq_ t z:=by
  rw [Boundary.Schedule.full_power s.F s.D s.big,actualProbe,originalPacking,NativeRename.complete_probes]
  exact SourceSeats.Boundary.full (s.network (s.oldTables G)) (s.numbering (s.oldTables G)) (s.rowWord (s.oldTables G))
    (s.colWord (s.oldTables G)) (s.labels (s.oldTables G)) (s.positive (s.oldTables G)) φ i t live z
include φ live in
theorem physical_jet {m q:ℕ} (points:Fin m→R) (j:Fin q):(2:R)^(SourceSchedule.physical s.level_/(4*2^s.dim_))∣
    NativeProbes.retain points (fun k=>s.actualProbe G eq_ t (points k)) q j:=
  MarkedSeats.jet_power _ _ (fun k=>s.physical_probe G eq_ φ i t live (points k)) q j
include φ live in
theorem physical_coefficient (j:ℕ):(2:R)^(SourceSchedule.physical s.level_/(4*2^s.dim_))∣
    (NativeLocalDeformation.polynomial (s.originalPacking (R:=R) G eq_) t).coeff j:=by
  rw [originalPacking,physical_polynomial]
  exact Scheduled.polynomial s (s.oldTables G) φ i t live j
end Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.original_models
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.original_clock
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.physical_group
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.physical_coefficient

#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.complete_modes
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Scheduled.Source.physical_jet
