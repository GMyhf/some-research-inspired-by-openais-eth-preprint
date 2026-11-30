import Paper7.OrdinaryMenuDiagonalLiteral

/-! The intermediate unreflected negative node on the same numbered
physical CNF, with parity for every retained probe and every zero-mode
group. Both the numeric file and the original signed padding are fixed. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeCauchy NativeRename SourceSeats ExposureSeats ExposedOrdinary
open ModeLabels MeshRatio SourceFormula CNFCloning DefinitionalCNF OrdinaryPermissions OrdinaryMenuPublic
open scoped Classical
variable {X R U:Type} [Fintype X] [CommRing R] [CommRing U] (H:Geometry X) (G:CNF X)
    (eq_:incidences H.shape=incidences G)
abbrev forwardBase:=forwardPack H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ (H.tensors (R:=R) G)
abbrev forwardOwner (i:Fin (H.k+2)):=forwardGroup H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ (H.tensors (R:=R) G) i
abbrev unreflected_:=NativeRename.transport (H.iso_ (R:=R) G eq_) (H.forwardBase G)
abbrev unreflectedOwner (i:Fin (H.k+2)):=NativeRename.owners (H.iso_ (R:=R) G eq_) (H.forwardBase G) (H.forwardOwner G i)
variable (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*U)
include φ in
theorem negative_child (n:ℕ) (g:Fin 64) (two:(2:U)=0) (z:R):
    ψ (contraction (SelectedRecurrence.childNet (symbols 0) (show 0<H.k+2 by omega) (prev (H.k+2)) z
      (H.unreflected_ G eq_) (H.unreflectedOwner G eq_ 0) (ZeroMode.empty _ 0 n) g))=
      if g=γ H.k 0 then (Nat.card (model G):U) else 1:=by
  rw [NativeRename.returns]
  have result:=negative_return (n:=n) (φ:=φ) (ψ:=ψ) (own:=H.owner) (l:=H.row_) (c:=H.col_) (fit:=H.fit_)
    (word:=γ H.k) (slots:=H.slots_) (diagonal:=H.diagonal_) (T:=H.tensors G) two z g
  rw [OrdinaryMenuPermission.value H.shape G eq_,map_natCast] at result
  exact result
include φ in
theorem negative_probe (two:(2:R)=0) (z:R):
    deformation (H.unreflected_ (R:=R) G eq_).P (leftValue (H.unreflected_ G eq_)) (rightValue (H.unreflected_ G eq_))
      (weights (H.unreflected_ G eq_).P (prev (H.k+2)) z)= (Nat.card (model G):R):=by
  rw [NativeRename.complete_probes]
  exact (negative_complete H.owner H.row_ H.col_ H.fit_ (γ H.k) H.slots_ H.diagonal_ (H.tensors G) φ two z).trans
    (OrdinaryMenuPermission.value H.shape G eq_)
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.negative_child
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.negative_probe
