import Paper7.AlgebraFrozenRecursion
import Paper7.AlgebraReadoutExamples

/-! The literal O[V]/(V^ell) coefficient order, its two nested power
bases, and the canonical-coordinate full polynomial shadow with a
coefficient for every original monomial. -/

namespace Paper7.NativeOrder

open TruncatedProbeMenu NativeCauchy NativeWords NativeShadow NativeNetwork AlgebraCapacity Polynomial
open scoped Polynomial BigOperators

variable {S K:Type} [CommRing S] [CommRing K] [Algebra Base S] [Algebra ℚ K]

noncomputable def polyOrder {I:Type} [Fintype I] (b:Module.Basis I Base S) (φ:S→+*K) (X:Type) :
    Order S (MvPolynomial X S) (MvPolynomial X K) :=
  orderOfBasis b MvPolynomial.C (MvPolynomial.map φ) (IsLocalization.ringHom_ext oddDenominators (Subsingleton.elim _ _))

abbrev Coeff (f:Base[X]) (ell:ℕ) := Jet (AdjoinRoot f) ell
abbrev QCoeff (f:Base[X]) (ell:ℕ) := Jet (AdjoinRoot (f.map rationalMap)) ell

noncomputable def twoBasis {f:Base[X]} (hf:f.Monic) (hd:0<f.natDegree) (ell:ℕ) :
    Module.Basis (Fin f.natDegree × Fin ell) Base (Coeff f ell) := by
  letI : Nontrivial (AdjoinRoot f) := nontrivial_of_ne _ _ (adjoin_of_ne_zero hf hd (one_ne_zero (α:=Base)))
  exact (AdjoinRoot.powerBasisAux' hf).smulTower (jetBasis (AdjoinRoot f) ell)

noncomputable def jetMap {S K:Type} [CommRing S] [CommRing K] (φ:S→+*K) (ell:ℕ) : Jet S ell→+*Jet K ell :=
  AdjoinRoot.lift ((AdjoinRoot.of ((X:K[X])^ell)).comp φ) (jetV K ell) (by
    rw [Polynomial.eval₂_pow,Polynomial.eval₂_X,jetV_pow])

theorem jetMap_mk {S K:Type} [CommRing S] [CommRing K] (φ:S→+*K) (ell:ℕ) (P:S[X]) :
    jetMap φ ell (AdjoinRoot.mk _ P)=AdjoinRoot.mk _ (P.map φ) := by
  rw [jetMap,AdjoinRoot.lift_mk,←Polynomial.eval₂_map,←AdjoinRoot.algebraMap_eq,←aeval_def,jetV,AdjoinRoot.aeval_eq]

noncomputable def toRational (f:Base[X]) (ell:ℕ) : Coeff f ell→+*QCoeff f ell := jetMap (adjoinMap rationalMap f) ell

theorem quotient_coord_map {S K:Type} [CommRing S] [CommRing K] (φ:S→+*K) {f:S[X]} (hf:f.Monic)
    (i:ℕ) (v:AdjoinRoot f) :
    quotientCoeff (hf.map φ) i (adjoinMap φ f v)=φ (quotientCoeff hf i v) := by
  obtain ⟨P,rfl⟩:=AdjoinRoot.mk_surjective v
  simp only [adjoinMap_mk,quotientCoeff,LinearMap.comp_apply,lcoeff_apply,AdjoinRoot.modByMonicHom_mk,
    ←Polynomial.coeff_map,Polynomial.map_modByMonic _ hf]

theorem jet_coord_map {S K:Type} [CommRing S] [CommRing K] (φ:S→+*K) (ell i:ℕ) (v:Jet S ell) :
    quotientCoeff (monic_X_pow ell) i (jetMap φ ell v)=φ (quotientCoeff (monic_X_pow ell) i v) := by
  obtain ⟨P,rfl⟩:=AdjoinRoot.mk_surjective v
  simp only [jetMap_mk,quotientCoeff,LinearMap.comp_apply,lcoeff_apply,AdjoinRoot.modByMonicHom_mk,
    ←Polynomial.coeff_map,Polynomial.map_modByMonic _ (monic_X_pow ell),Polynomial.map_pow,Polynomial.map_X]

noncomputable def uv {B:Type} [CommRing B] {f:B[X]} (hf:f.Monic) (ell u v:ℕ) (x:Jet (AdjoinRoot f) ell) : B :=
  quotientCoeff hf u (quotientCoeff (monic_X_pow ell) v x)

theorem uv_rational {f:Base[X]} (hf:f.Monic) (ell i j:ℕ) (x:Coeff f ell) :
    uv (hf.map rationalMap) ell i j (toRational f ell x)=rationalMap (uv hf ell i j x) := by
  rw [uv,toRational,jet_coord_map,quotient_coord_map];rfl

noncomputable def source {f:Base[X]} (hf:f.Monic) (hd:0<f.natDegree) (ell:ℕ) (X:Type) :=
  polyOrder (twoBasis hf hd ell) (toRational f ell) X

theorem coefficient_shadow {X:Type} {f:Base[X]} (hf:f.Monic) (hd:0<f.natDegree) {ell H p:ℕ}
    {N:Net (MvPolynomial X (Coeff f ell))} (T:Run (source hf hd ell X) H p N) :
    ∃E:MvPolynomial X (Coeff f ell),∀m:X→₀ℕ,
      MvPolynomial.coeff m T.execute=
      toRational f ell (MvPolynomial.coeff m (contraction N))+
        (2:QCoeff f ell)^(p+1)*toRational f ell (MvPolynomial.coeff m E) := by
  obtain ⟨e,he⟩:=T.sound
  refine ⟨e,fun m=>?_⟩
  change T.execute=MvPolynomial.map (toRational f ell) (contraction N)+
    (2:MvPolynomial X (QCoeff f ell))^(p+1)*MvPolynomial.map (toRational f ell) e at he
  have eq:=congrArg (MvPolynomial.coeff m) he
  rw [show (2:MvPolynomial X (QCoeff f ell))=MvPolynomial.C (2:QCoeff f ell) from (map_ofNat MvPolynomial.C 2).symm,
    ←map_pow,MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,MvPolynomial.coeff_map] at eq
  exact eq

#print axioms twoBasis
#print axioms uv_rational
#print axioms coefficient_shadow

end Paper7.NativeOrder
