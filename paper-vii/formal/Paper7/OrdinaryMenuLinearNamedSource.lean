import Paper7.OrdinaryMenuBoundaryNamedRoot
import Paper7.OrdinaryMenuLiteralObservations
import Paper7.OrdinaryMenuOrdinalCoefficients
import Paper7.OrdinaryMenuFreshOrder

/-! The signed linear layout accepts every fixed bounded-occurrence
width-three source covered by the original construction. Its real
source level and appended literal count use the same numbered graph. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LinearSource
open SourceSeats SourceFormula SourceHost SourceFilling CNFCloning OrdinaryPermissions DefinitionalCNF
open OrdinaryMenuThreshold.CountSchedule OrdinaryMenuCore.Padded Boundary.Scheduled NativeNetwork NativePackets ModeLabels
open scoped Classical BigOperators
attribute [local irreducible] NamedD.oldLabel NamedD.subdivisionLabel
variable {X R:Type} [Fintype X] [DecidableEq X] [CommRing R] (s:Source X)
abbrev blocks:=OrdinaryMenuThreshold.CountSchedule.batches s.F
abbrev order:=completionOrder (h:=blocks s) s.F s.rows s.cols
abbrev signs:=OrdinaryMenuCore.Padded.fixed s.F s.rows s.cols (order s).name
abbrev file (G:CNF X):=OrdinaryMenuCore.Padded.host G (signs s)
private theorem room:15*s.dim_+4≤s.level_:=by
  have big:=s.big
  change SourceSchedule.cutoff s.D≤s.level_ at big
  unfold SourceSchedule.cutoff at big
  change 15*(2*(s.level_/131072))+4≤s.level_
  omega
theorem quarter_fits (v w:SourceSeats.Word s.dim_ 64):
    adjust (oldLoad (sideOwner s.F) s.rows s.cols v w)≤SourceSeats.height s.dim_ (quarter s.F):=by
  have good:=s.fits v w
  have live:=s.active
  have plenty:=room s
  have exponent:s.level_-4-13*s.dim_=1+((s.level_-(15*s.dim_+4))+(2*s.dim_-1)):=by omega
  have halves:SourceSeats.height s.dim_ s.copies_=2*SourceSeats.height s.dim_ (quarter s.F):=by
    change 3*2^(s.level_-4-13*s.dim_)*4*2^s.dim_=2*((3*2^(s.level_-(15*s.dim_+4))*2^(2*s.dim_-1))*4*2^s.dim_)
    rw [exponent,pow_add,pow_add]
    ring
  rw [halves] at good
  unfold adjust
  split <;> omega
theorem mass_eq:Observations.mass s.dim_ (blocks s)=SourceSchedule.physical s.level_:=
  OrdinaryMenu.printed_wires s.level_ s.dim_ (room s) s.active
theorem added_balance:Fintype.card (Position s.F×Bool)+2*(order s).n=SourceSchedule.physical s.level_:=by
  let T:OrdinaryMenu.Tensors (sideOwner s.F) ℤ:=fun _ _=>0
  let chart:=OrdinaryMenuPublic.packed (sideOwner s.F) s.rows s.cols T s.ports s.active (quarter_fits s)
  have actual:=literal_wires s.F s.rows s.cols T (order s).name chart
  change 2*lengthSum (OrdinaryMenuCore.Padded.host s.F (signs s))=Observations.mass s.dim_ (blocks s) at actual
  rw [literal_count,mass_eq] at actual
  rw [Fintype.card_prod,Fintype.card_bool,PhysicalCells.positions]
  omega
variable (G:CNF X) (eq_:incidences s.F=incidences G)
theorem models:Nat.card (OrdinaryMenuThreshold.Model (file s G))=Nat.card (OrdinaryMenuThreshold.Model G):=
  OrdinaryMenuCore.Padded.value G (signs s)
include eq_ in
theorem literal_balance:size (file s G)+Fintype.card (Position s.F×Bool)=SourceSchedule.physical s.level_+size s.F:=by
  have extent:=signed_size eq_ (signs s) (signs s)
  have amount:size (file s s.F)=size s.F+2*(order s).n:=by
    simp only [file,size,OrdinaryMenuCore.Padded.rows,Fintype.card_sum,Fintype.card_fin]
    omega
  have total:=added_balance s
  change size (file s G)=size (file s s.F) at extent
  omega
include eq_ in
theorem selected_clock:Nat.clog 2 (size (file s G))=s.level_:=
  SourceSchedule.original_size _ _ _ (literal_balance s G eq_)
include eq_ in
theorem linear_size:size s.F≤size (file s G) ∧ size (file s G)≤673*(size s.F+1) ∧
    size (file s G)≤2*SourceSchedule.physical s.level_ ∧ SourceSchedule.physical s.level_≤2*size (file s G):=by
  have balance:=literal_balance s G eq_
  have volume:48*(size s.F+Fintype.card (Position s.F×Bool)+2)≤SourceSchedule.physical s.level_:=SourceSchedule.volume _ _
  have cost:=OrdinaryMenuThreshold.CountSchedule.linear s.F s.wid
  change size s.F≤PermissionUniversalSchedule.padded s.level_ (size s.F) (Fintype.card (Position s.F)) ∧
    PermissionUniversalSchedule.padded s.level_ (size s.F) (Fintype.card (Position s.F))≤_ at cost
  rw [Fintype.card_prod,Fintype.card_bool] at balance volume
  unfold PermissionUniversalSchedule.padded at cost
  change size s.F≤SourceSchedule.physical s.level_+size s.F-2*Fintype.card (Position s.F) ∧
    SourceSchedule.physical s.level_+size s.F-2*Fintype.card (Position s.F)≤_ at cost
  omega
abbrev numerical (x:Observations.Item s.dim_ (blocks s) R):R:=
  LiteralMenu.value s.F G eq_ s.rows s.cols s.ports s.active (quarter_fits s) (order s).name x
theorem divides (φ:TruncatedProbeMenu.Base→+*R) (x:Observations.Item s.dim_ (blocks s) R):
    (2:R)^(Observations.power x)∣numerical s G eq_ x:=by
  unfold numerical
  rw [LiteralMenu.value_eq]
  exact Observations.divides (sideOwner s.F) s.rows s.cols s.ports s.active (quarter_fits s) (s.oldTables G) φ x
abbrev chart:=LiteralMenu.layout (R:=R) s.F G eq_ s.rows s.cols s.ports s.active (quarter_fits s) (order s).name
theorem polynomial (φ:TruncatedProbeMenu.Base→+*R) (i:Fin s.dim_) (t:FinitePrecision.Word (s.dim_+1))
    (live:Active i.val t) (j:ℕ):(2:R)^(SourceSchedule.physical s.level_/16)∣
      (NativeLocalDeformation.polynomial (chart s G eq_) t).coeff j:=by
  rw [←mass_eq s]
  unfold chart LiteralMenu.layout
  rw [NativeRename.physical_polynomial]
  exact Observations.coefficients (sideOwner s.F) s.rows s.cols (s.oldTables G) s.ports s.active (quarter_fits s) i t φ live j
end Paper7.OrdinaryMenuPublic.LinearSource
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.quarter_fits
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.selected_clock
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.linear_size
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.divides
#print axioms Paper7.OrdinaryMenuPublic.LinearSource.polynomial
