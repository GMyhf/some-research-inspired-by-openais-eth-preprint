import Paper7.OrdinaryMenuDiagonalLiteral
import Paper7.OrdinaryMenuCertifiedRename
import Paper7.OrdinaryMenuOrdinalFrozen

/-! The two root certificates have the same literal old and fresh wire
types and working probe list. On each certificate every wire permutation
itself stays fixed throughout the old sign cube. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeCauchy NativeMesh NativeShadow NativeRename SourceSeats ModeLabels
open NativeLocalDeformation DefinitionalCNF OrdinaryPermissions OrdinaryMenuPublic
open scoped Classical
variable {X R S:Type} [Fintype X] [CommRing R] [CommRing S] (H:Geometry X) (G:CNF X)
    (eq_:OrdinaryPermissions.incidences H.shape=OrdinaryPermissions.incidences G)
variable {u:ℕ} (hu:0<u) (ua:u≤H.k+2) (room:u≤Observations.mass (H.k+2) (batches_ H.shape))
  (points:Points (H.k+2) u→Fin (Observations.mass (H.k+2) (batches_ H.shape)*(2^(H.k+2+1)-1)+1)→S)
  (sep:∀t,NativeProbes.Separated (points t))
def exposingRoot:Frozen S (H.printed (R:=R) G):=
  certified (H.iso_ (R:=R) G eq_) (visible H.owner (records_ H.shape) H.k H.active (H.tensors G)
    hu ua room points sep)
def hidingRoot:Frozen S (H.printed (R:=R) G):=
  certified (H.iso_ (R:=R) G eq_) (NumberedRoot.frozen H.owner H.row_ H.col_ (H.tensors G)
    H.ports (by omega:0<H.k+2) H.fit_ hu ua room points sep)
theorem exposing_packing:
    (exposingRoot (R:=R) H G eq_ hu ua room points sep).F=H.exposed (R:=R) G eq_:=rfl
theorem hiding_packing:
    (hidingRoot (R:=R) H G eq_ hu ua room points sep).F=H.hidden (R:=R) G eq_:=rfl
theorem exposing_owner (t:Points (H.k+2) u):
    (exposingRoot (R:=R) H G eq_ hu ua room points sep).views t=
      H.exposingOwners (R:=R) G eq_ ⟨_,t.property.2.trans_le ua⟩:=rfl
theorem hiding_owner (t:Points (H.k+2) u):
    (hidingRoot (R:=R) H G eq_ hu ua room points sep).views t=
      H.hidingOwners (R:=R) G eq_ ⟨_,t.property.2.trans_le ua⟩:=rfl
theorem probes_agree (t:Points (H.k+2) u) (j:Fin (Observations.mass (H.k+2) (batches_ H.shape)*(2^(H.k+2+1)-1)+1)):
    (exposingRoot (R:=R) H G eq_ hu ua room points sep).probes t j=
      (hidingRoot (R:=R) H G eq_ hu ua room points sep).probes t j:=rfl

variable {U:Type} [CommRing U] (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*U)
include φ in
theorem from_samples (hp:(2:U)^(H.k+2+1)=0)
    (nodes:Fin (NativePackets.wires (H.exposed (R:=R) G eq_).P*(2^(H.k+2+1)-1)+1)→R)
    (separated:NativeProbes.Separated nodes):
    ψ ((NativeProbes.interpolate nodes (fun j=>deformation (H.exposed G eq_).P
      (leftValue (H.exposed G eq_)) (rightValue (H.exposed G eq_))
      (weights (H.exposed G eq_).P (origin (H.k+2)+1) (nodes j)))).eval 0)=(Nat.card (model G):U):=by
  let F:=H.exposed (R:=R) G eq_
  let t:=origin (H.k+2)+1
  let Y:=NativeLocalDeformation.polynomial F t
  have measured:(fun j=>deformation F.P (leftValue F) (rightValue F) (weights F.P t (nodes j)))=
      fun j=>Y.eval (nodes j):=funext (fun j=>(NativeLocalDeformation.evaluated F t (nodes j)).symm)
  change ψ ((NativeProbes.interpolate nodes (fun j=>deformation F.P (leftValue F) (rightValue F)
    (weights F.P t (nodes j)))).eval 0)=_
  rw [measured,NativeProbes.interpolate_exact nodes separated Y (Nat.lt_succ_of_le (NativeLocalDeformation.degree F t)),
    NativeLocalDeformation.evaluated]
  exact H.exposed_probe G eq_ φ ψ hp
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.exposingRoot
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.hidingRoot
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.from_samples
