import Paper7.OrdinaryMenuDiagonalLiteral
import Paper7.OrdinaryMenuLiteralWireMaps

/-! The actual row and column names in both packings are given by
permutations printed solely from the input shape. Each equality singles
out an explicit physical equivalence shared by the entire sign cube. -/
noncomputable section
namespace Paper7.NativeRename
open NativePackets NativeNetwork
variable {R:Type} [CommRing R] {N C:Net R} {a B:ℕ}
omit [CommRing R] in
theorem transport_names (I:Iso N C) (F:Packing N a B)
    (r:Row F.P≃N.E) (c:Col F.P≃N.E) (w:N.E≃C.E)
    (hr:F.rowWire=r) (hc:F.colWire=c) (hw:I.edges=w):
    (transport I F).rowWire=r.trans w ∧ (transport I F).colWire=c.trans w:=by
  subst r;subst c;subst w;exact ⟨rfl,rfl⟩
end Paper7.NativeRename
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets SourceSeats NativeRename ModeLabels
open DefinitionalCNF OrdinaryPermissions OrdinaryMenuPublic OrdinaryMenuCore.Padded
variable {X R:Type} [Fintype X] [CommRing R] (H:Geometry X) (G:CNF X)
    (eq_:OrdinaryPermissions.incidences H.shape=OrdinaryPermissions.incidences G)
def commonEdges:=LiteralPorts.dataEdges H.shape H.row_ H.col_ H.name
def exposedNames:=(exposedMap H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_).trans H.commonEdges
def hiddenNames:=(maskedMap H.owner H.row_ H.col_ H.ports (by omega:0<H.k+2) H.fit_).trans H.commonEdges
theorem exposed_wires:
    (H.exposed (R:=R) G eq_).rowWire=H.exposedNames ∧ (H.exposed (R:=R) G eq_).colWire=H.exposedNames:=
  transport_names (H.iso_ (R:=R) G eq_) (H.shownBase G) _ _ H.commonEdges
    (exposed_row_map H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ (H.tensors G))
    (exposed_col_map H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ (H.tensors G))
    (LiteralPorts.actual_edges H.shape G H.row_ H.col_ H.name eq_)
theorem hidden_wires:
    (H.hidden (R:=R) G eq_).rowWire=H.hiddenNames ∧ (H.hidden (R:=R) G eq_).colWire=H.hiddenNames:=
  transport_names (H.iso_ (R:=R) G eq_) (H.hiddenBase G) _ _ H.commonEdges
    (masked_row_map H.owner H.row_ H.col_ H.ports (by omega) H.fit_ (H.tensors G))
    (masked_col_map H.owner H.row_ H.col_ H.ports (by omega) H.fit_ (H.tensors G))
    (LiteralPorts.actual_edges H.shape G H.row_ H.col_ H.name eq_)
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.exposed_wires
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.hidden_wires
