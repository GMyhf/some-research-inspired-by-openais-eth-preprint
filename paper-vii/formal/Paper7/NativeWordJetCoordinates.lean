import Paper7.NativeWordJetEquivalence
import Paper7.AlgebraNativeWordCoordinates
import Paper7.AlgebraFrozenOrder
import Paper7.AlgebraPermissionCompanionPolynomial
import Paper7.FinitePrecisionCountOracle

/-! The commuting quotient identification preserves the original
two-level basis coordinates, including the extension/jet index order. -/
namespace Paper7.NativeWordJet
open Polynomial MainReconstruction
open scoped Polynomial

theorem jet_basis_repr (A:Type) [CommRing A] [Nontrivial A] (ell:ℕ)
    (x:Jet A ell) (j:Fin ell):
    (AlgebraCapacity.jetBasis A ell).repr x j=readJet ell j x:=by
  rw [AlgebraCapacity.jetBasis,Module.Basis.repr_reindex_apply,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  rfl

theorem tower_coordinate {A I:Type} [CommRing A] [Nontrivial A]
    [Algebra TruncatedProbeMenu.Base A] [Fintype I]
    (b:Module.Basis I TruncatedProbeMenu.Base A) (w ell:ℕ)
    (x:NativeWords.Word (Jet A ell) w) (i:I) (j:Fin ell):
    NativeFinite.coord b w (readJet ell j (equiv A w ell x)) i=
      NativeFinite.coord (b.smulTower (AlgebraCapacity.jetBasis A ell)) w x (i,j):=by
  obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x
  rw [retained,NativeFinite.coord_reduce,NativeFinite.coord_reduce,
    Module.Basis.smulTower_repr_mk,jet_basis_repr]

theorem original_coordinate (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    {n:ℕ} (degree:f.natDegree=n+1) (w ell:ℕ)
    (x:NativeWords.Word (NativeOrder.Coeff f ell) w) (i:Fin (n+1)) (j:Fin ell):
    NativeFinite.coord (PermissionCompanionPolynomial.basis f hm degree) w
      (readJet ell j (equiv (AdjoinRoot f) w ell x)) i=
      NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
        ((finCongr degree).symm i,j) x:=by
  letI:Nontrivial (AdjoinRoot f):=nontrivial_of_ne _ _
    (AlgebraCapacity.adjoin_of_ne_zero hm (by omega)
      (one_ne_zero (α:=TruncatedProbeMenu.Base)))
  change NativeFinite.coord (PermissionCompanionPolynomial.basis f hm degree) w
      (readJet ell j (equiv (AdjoinRoot f) w ell x)) i=
    NativeFinite.coord ((AdjoinRoot.powerBasisAux' hm).smulTower
      (AlgebraCapacity.jetBasis (AdjoinRoot f) ell)) w x ((finCongr degree).symm i,j)
  rw [←tower_coordinate]
  unfold NativeFinite.coord PermissionCompanionPolynomial.basis
  rw [Module.Basis.repr_reindex_apply]
  rfl

#print axioms tower_coordinate
#print axioms original_coordinate
end Paper7.NativeWordJet
