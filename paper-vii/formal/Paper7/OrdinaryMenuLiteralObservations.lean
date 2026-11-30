import Paper7.OrdinaryMenuPaddedLiteralReads
import Paper7.OrdinaryMenuOrdinalObservations
import Paper7.OrdinaryMenuProbeRename

/-! Every coordinate of the numerical first-level menu is evaluated on
the literal padded input file. Both sides use the same public wire and
factor naming isomorphism, for arbitrary signs on the original CNF. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.LiteralMenu
open SourceSeats SourceHost SourceFormula SourceFilling CNFCloning DefinitionalCNF OrdinaryPermissions
open NativePackets NativeNetwork ModeLabels NativeRename OrdinaryMenuPublic
open scoped Classical BigOperators
variable {X R:Type} [Fintype X] [CommRing R] {a h k:ℕ} (F G:CNF X) (eq_:incidences F=incidences G)
  (l:Nodes F→Word a 64) (c:Position F→Word a 64) (ports:Order (Position F)) (pos:0<a)
  (fit:∀v w,adjust (oldLoad (sideOwner F) l c v w)≤height a (OrdinaryMenu.baselineQuarter a h))
  (name:Fin k≃Additional (h:=h) F l c)
local notation "ten₀" => OrdinaryMenuPermission.signed (A:=R) F G
local notation "iso₀" => LiteralPorts.actual (R:=R) F G l c name eq_
local notation "base₀" => OrdinaryMenuPublic.packed (sideOwner F) l c ten₀ ports pos fit
local notation "owner₀" => OrdinaryMenuPublic.owners (sideOwner F) l c ten₀ ports pos fit
abbrev layout:=NativeRename.transport iso₀ base₀
abbrev group (i:Fin a):=NativeRename.owners iso₀ base₀ (owner₀ i)
local notation "layout₀" => layout F G eq_ l c ports pos fit name
local notation "group₀" => group F G eq_ l c ports pos fit name
abbrev selected (i:Fin a) (t:FinitePrecision.Word (a+1)) (z:R) {m:ℕ} (mode:Observations.Address a h i m) (g:Fin 64):=
  contraction (SelectedRecurrence.childNet (symbols i) i.isLt t z layout₀ (group₀ i) mode g)
abbrev probe (t:FinitePrecision.Word (a+1)) (z:R):=
  deformation (layout₀).P (leftValue layout₀) (rightValue layout₀) (weights (layout₀).P t z)
local notation "chosen₀" => selected F G eq_ l c ports pos fit name
local notation "probe₀" => probe F G eq_ l c ports pos fit name

def value:Observations.Item a h R→R
  | .group i t _ z β g=>chosen₀ i t z β g
  | .products i t _ z β terms gs _=>∑j∈terms,∏g∈gs,chosen₀ i t z (β j) g
  | .probe _ t _ z=>probe₀ t z
  | .jet _ t _ points j=>NativeProbes.retain points (fun z=>probe₀ t (points z)) _ j

theorem selected_eq (i:Fin a) (t:FinitePrecision.Word (a+1)) (z:R) {m:ℕ}
    (β:Observations.Address a h i m) (g:Fin 64):chosen₀ i t z β g=
      Observations.child (sideOwner F) l c ports pos fit ten₀ i t z β g:=
  NativeRename.returns iso₀ base₀ (owner₀ i) (symbols i) i.isLt t z β g

theorem probe_eq (t:FinitePrecision.Word (a+1)) (z:R):probe₀ t z=
    Observations.whole (sideOwner F) l c ports pos fit ten₀ t z:=NativeRename.complete_probes iso₀ base₀ t z

theorem value_eq (item:Observations.Item a h R):value F G eq_ l c ports pos fit name item=
    Observations.value (sideOwner F) l c ports pos fit ten₀ item:=by
  cases item with
  | group i t _ z β g=>exact selected_eq F G eq_ l c ports pos fit name i t z β g
  | products i t _ z β terms gs _=>simp only [value,Observations.value,selected_eq]
  | probe i t _ z=>exact probe_eq F G eq_ l c ports pos fit name t z
  | jet i t _ points j=>simp only [value,Observations.value,probe_eq]
end Paper7.OrdinaryMenuCore.Padded.LiteralMenu
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralMenu.selected_eq
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralMenu.value_eq
