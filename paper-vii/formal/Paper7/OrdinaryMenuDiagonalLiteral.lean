import Paper7.OrdinaryMenuDiagonalLiteralSize
import Paper7.OrdinaryMenuDiagonalProbes
import Paper7.OrdinaryMenuDiagonalLiftedList
import Paper7.OrdinaryMenuProbeRename
import Paper7.OrdinaryMenuFreshOrder

/-! Both geometries of the layout counterexample use the same physical
variables, signed unit clauses, literal positions and tensor tables of
one actual CNF. The root equalities below quantify over the whole old
sign family after the unit list has been fixed. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal
open NativeNetwork NativePackets NativeCauchy NativeRename SourceSeats ExposureSeats ExposedOrdinary ModeLabels SourceFormula CNFCloning
open SourceHost DefinitionalCNF OrdinaryPermissions OrdinaryMenuCore.Padded OrdinaryMenuPublic
open scoped Classical
structure Geometry (X:Type) [Fintype X] where
  shape:CNF X
  k:ℕ
  active:Schedule.dim (records_ shape) (incidences_ shape)=k+2
  ports:Order (Position shape)
  units:ℕ
  name:Fin units≃Additional (h:=batches_ shape) shape (labels shape k) (columns shape k)
variable {X R U:Type} [Fintype X] [CommRing R] [CommRing U] (H:Geometry X) (G:CNF X)
  (eq_:incidences H.shape=incidences G)
namespace Geometry
def named (F:CNF X) (k:ℕ) (active:Schedule.dim (records_ F) (incidences_ F)=k+2)
    (ports:Order (Position F)):Geometry X where
  shape:=F
  k:=k
  active:=active
  ports:=ports
  units:=(completionOrder (h:=batches_ F) F (labels F k) (columns F k)).n
  name:=(completionOrder (h:=batches_ F) F (labels F k) (columns F k)).name
theorem named_order (F:CNF X) (k:ℕ) (active:Schedule.dim (records_ F) (incidences_ F)=k+2)
    (ports:Order (Position F)):(named F k active ports).name=
      (completionOrder (h:=batches_ F) F (labels F k) (columns F k)).name:=rfl
abbrev owner:=sideOwner H.shape
abbrev row_:=labels H.shape H.k
abbrev col_:=columns H.shape H.k
abbrev slots_:=tiles (E:=Position H.shape) (records_ H.shape) H.k H.active
theorem diagonal_ (i:Position H.shape):cell (ExposureSeats.seat (H.slots_ i) 0)=(γ H.k,γ H.k):=aligned _ _ H.active i
abbrev tensors:=OrdinaryMenuPermission.signed (A:=R) H.shape G
abbrev printed:=LiteralPorts.literal (R:=R) H.shape G H.row_ H.col_ H.name
abbrev iso_:=LiteralPorts.actual (R:=R) H.shape G H.row_ H.col_ H.name eq_
abbrev fit_:=fill H.owner (records_ H.shape) H.k H.active
abbrev hiddenBase:=OrdinaryMenuPublic.packed H.owner H.row_ H.col_ (H.tensors (R:=R) G) H.ports (by omega:0<H.k+2) H.fit_
abbrev hiddenOwner (i:Fin (H.k+2)):=OrdinaryMenuPublic.owners H.owner H.row_ H.col_ (H.tensors (R:=R) G) H.ports (by omega:0<H.k+2) H.fit_ i
abbrev shownBase:=OrdinaryMenuDiagonal.packed H.owner (records_ H.shape) H.k H.active (H.tensors (R:=R) G)
abbrev shownOwner (i:Fin (H.k+2)):=owners_ H.owner (records_ H.shape) H.k H.active (H.tensors (R:=R) G) i
abbrev hidden:=NativeRename.transport (H.iso_ (R:=R) G eq_) (H.hiddenBase G)
abbrev exposed:=NativeRename.transport (H.iso_ (R:=R) G eq_) (H.shownBase G)
abbrev hidingOwners (i:Fin (H.k+2)):=NativeRename.owners (H.iso_ (R:=R) G eq_) (H.hiddenBase G) (H.hiddenOwner G i)
abbrev exposingOwners (i:Fin (H.k+2)):=NativeRename.owners (H.iso_ (R:=R) G eq_) (H.shownBase G) (H.shownOwner G i)
theorem size_:
    OrdinaryMenuThreshold.CountSchedule.size (file H.shape H.k H.name)=
      PermissionUniversalSchedule.padded (Schedule.lam (records_ H.shape) (incidences_ H.shape)) (records_ H.shape) (incidences_ H.shape):=
  literal_size H.shape H.k H.active H.name
variable (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*U)
include φ
theorem hidden_child (i:Fin (H.k+2)) (t:FinitePrecision.Word (H.k+2+1)) (z:R) (live:Active i.val t)
    {m:ℕ} (β:SelectedRows.Address (symbols (r:=64) (b:=2*baseCopies H.k (batches_ H.shape)) i) i.val m) (g:Fin 64):
    (2:R)^(NativePackets.wires (H.hidden (R:=R) G eq_).P/(16*64))∣contraction (SelectedRecurrence.childNet (symbols i)
      i.isLt t z (H.hidden G eq_) (H.hidingOwners G eq_ i) β g):=by
  rw [NativeRename.returns]
  exact OrdinaryMenuPublic.group H.owner H.row_ H.col_ (H.tensors G) H.ports (by omega) H.fit_ i t z φ live β g
theorem hidden_probe (i:Fin (H.k+2)) (t:FinitePrecision.Word (H.k+2+1)) (z:R) (live:Active i.val t):
    (2:R)^(NativePackets.wires (H.hidden (R:=R) G eq_).P/16)∣deformation (H.hidden G eq_).P (leftValue (H.hidden G eq_))
      (rightValue (H.hidden G eq_)) (weights (H.hidden G eq_).P t z):=by
  rw [NativeRename.complete_probes]
  exact OrdinaryMenuPublic.completed H.owner H.row_ H.col_ (H.tensors G) H.ports (by omega) H.fit_ i t z φ live
theorem exposed_child (n:ℕ) (g:Fin 64) (hp:(2:U)^(H.k+2+1)=0):
    ψ (contraction (SelectedRecurrence.childNet (symbols 0) (show 0<H.k+2 by omega) (origin (H.k+2)+1) 0
      (H.exposed G eq_) (H.exposingOwners G eq_ 0) (ZeroMode.empty _ 0 n) g))=
      if g=γ H.k 0 then (Nat.card (model G):U) else 1:=by
  rw [NativeRename.returns,working_window H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ (H.tensors G) φ ψ hp g]
  rw [OrdinaryMenuPermission.value H.shape G eq_,map_natCast]
theorem exposed_parity (n:ℕ) (g:Fin 64) (two:(2:U)=0) (z:R):
    ψ (contraction (SelectedRecurrence.childNet (symbols 0) (show 0<H.k+2 by omega) (origin (H.k+2)+1) z
      (H.exposed G eq_) (H.exposingOwners G eq_ 0) (ZeroMode.empty _ 0 n) g))=
      if g=γ H.k 0 then (Nat.card (model G):U) else 1:=by
  rw [NativeRename.returns,working_parity H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ (H.tensors G) φ ψ two z g]
  rw [OrdinaryMenuPermission.value H.shape G eq_,map_natCast]
theorem exposed_probe (hp:(2:U)^(H.k+2+1)=0):
    ψ (deformation (H.exposed G eq_).P (leftValue (H.exposed G eq_)) (rightValue (H.exposed G eq_))
      (weights (H.exposed G eq_).P (origin (H.k+2)+1) 0))=(Nat.card (model G):U):=by
  rw [NativeRename.complete_probes,prescribed_window (φ:=φ) (ψ:=ψ) (own:=H.owner) (l:=H.row_) (c:=H.col_) (fit:=H.fit_) (word:=γ H.k) (slots:=H.slots_) (diagonal:=H.diagonal_) (T:=H.tensors G) hp,
    OrdinaryMenuPermission.value H.shape G eq_,map_natCast]
theorem exposed_probe_parity (two:(2:U)=0) (z:R):
    ψ (deformation (H.exposed G eq_).P (leftValue (H.exposed G eq_)) (rightValue (H.exposed G eq_))
      (weights (H.exposed G eq_).P (origin (H.k+2)+1) z))=(Nat.card (model G):U):=by
  rw [NativeRename.complete_probes,prescribed_parity (φ:=φ) (ψ:=ψ) (own:=H.owner) (l:=H.row_) (c:=H.col_) (fit:=H.fit_) (word:=γ H.k) (slots:=H.slots_) (diagonal:=H.diagonal_) (T:=H.tensors G) two z,
    OrdinaryMenuPermission.value H.shape G eq_,map_natCast]
end Geometry
end Paper7.OrdinaryMenuDiagonal.Literal
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.hidden_child
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.exposed_child
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.exposed_probe
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.exposed_probe_parity
