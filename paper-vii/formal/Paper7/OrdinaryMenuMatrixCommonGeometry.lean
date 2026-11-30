import Paper7.OrdinaryMenuMatrixDecision

/-! Matrix inputs of the same public order have the identical physical
incidence file and the very same graph-only pair of certified layouts.
The old signs of the two chronological files may differ arbitrarily on
their permitted coordinates. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
open OrdinaryMenuPublic OrdinaryPermissions SourceFormula
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParitySignedHost.raw

theorem same_order (p q:Graph) (same:p.n=q.n) : (actual p).d=(actual q).d:=
  Nat.succ.inj ((order p).trans ((congrArg GlobalParityPaddedCount.N same).trans (order q).symm))

private theorem incidence_of (j:Job):incidences (surface j)=incidences (Chronological.shape j.d).F:=
  (OrderedSurface.Input.same (Chronological.shape j.d) (Chronological.lifted j.clock j.s)).symm

private theorem shape_incidence {d e:ℕ} (same:d=e):HEq (incidences (Chronological.shape d).F) (incidences (Chronological.shape e).F):=by
  subst e
  rfl

theorem same_file_incidence (p q:Graph) (same:p.n=q.n):
    HEq (incidences (surface (actual p))) (incidences (surface (actual q))):=
  (heq_of_eq (incidence_of (actual p))).trans
    ((shape_incidence (same_order p q same)).trans (heq_of_eq (incidence_of (actual q)).symm))

private theorem layout_at {d e:ℕ} (same:d=e) (k:ℕ) (one:Chronological.dimension d=k+2) (two:Chronological.dimension e=k+2):
    HEq (pairGeometry d k one) (pairGeometry e k two):=by
  subst e
  rfl

theorem same_pair (p q:Graph) (same:p.n=q.n) (k:ℕ)
    (one:Chronological.dimension (actual p).d=k+2) (two:Chronological.dimension (actual q).d=k+2):
    HEq (pairGeometry (actual p).d k one) (pairGeometry (actual q).d k two):=
  layout_at (same_order p q same) k one two

#print axioms same_order
#print axioms same_file_incidence
#print axioms same_pair
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
