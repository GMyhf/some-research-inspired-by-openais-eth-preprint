import Paper7.AlgebraNativeFiniteRecursion
import Paper7.AlgebraFrozenOrder

/-! Specialization to the original monic extension and nilpotent jet
order. Its rational embedding is proved injective, so finite-word
correctness has no additional faithfulness assumption. -/

namespace Paper7.NativeOrder

open TruncatedProbeMenu NativeCauchy NativeShadow NativeNetwork AlgebraCapacity Polynomial
open scoped Polynomial BigOperators

theorem adjoinMap_injective {S K : Type} [CommRing S] [CommRing K]
    (φ : S→+*K) (inj : Function.Injective φ) {f : S[X]} (hf : f.Monic) :
    Function.Injective (adjoinMap φ f) := by
  intro x y h
  apply (AdjoinRoot.mk_leftInverse hf).injective
  ext i
  change quotientCoeff hf i x=quotientCoeff hf i y
  apply inj
  rw [←quotient_coord_map φ hf,←quotient_coord_map φ hf,h]

theorem jetMap_injective {S K : Type} [CommRing S] [CommRing K]
    (φ : S→+*K) (inj : Function.Injective φ) (ell : ℕ) : Function.Injective (jetMap φ ell) := by
  intro x y h
  apply (AdjoinRoot.mk_leftInverse (monic_X_pow ell)).injective
  ext i
  change quotientCoeff (monic_X_pow ell) i x=quotientCoeff (monic_X_pow ell) i y
  apply inj
  rw [←jet_coord_map φ ell,←jet_coord_map φ ell,h]

theorem toRational_injective {f : Base[X]} (hf : f.Monic) (ell : ℕ) :
    Function.Injective (toRational f ell) :=
  jetMap_injective (adjoinMap rationalMap f) (adjoinMap_injective rationalMap rationalMap_injective hf) ell

noncomputable def numericOrder {f : Base[X]} (hf : f.Monic) (hd : 0<f.natDegree) (ell : ℕ) :
    Order (Coeff f ell) (Coeff f ell) (QCoeff f ell) :=
  orderOfBasis (twoBasis hf hd ell) (RingHom.id _) (toRational f ell)
    (IsLocalization.ringHom_ext oddDenominators (Subsingleton.elim _ _))

theorem numeric_words {f : Base[X]} (hf : f.Monic) (hd : 0<f.natDegree)
    {ell H p : ℕ} {N : Net (Coeff f ell)} (T : Run (numericOrder hf hd ell) H p N) :
    Run.legalWords (twoBasis hf hd ell) T (p+1) ∧
    Run.words (twoBasis hf hd ell) T (p+1)=NativeWords.reduce (Coeff f ell) (p+1) (contraction N) :=
  Run.words_root (twoBasis hf hd ell) (toRational_injective hf ell) T

theorem numeric_coordinates {f : Base[X]} (hf : f.Monic) (hd : 0<f.natDegree)
    {ell H p : ℕ} {N : Net (Coeff f ell)} (T : Run (numericOrder hf hd ell) H p N)
    (i : Fin f.natDegree × Fin ell) :
    NativeFinite.coord (twoBasis hf hd ell) (p+1) (Run.words (twoBasis hf hd ell) T (p+1)) i=
      TruncatedProbeMenu.reduce (p+1) ((twoBasis hf hd ell).repr (contraction N) i) := by
  rw [(numeric_words hf hd T).2,NativeFinite.coord_reduce]

#print axioms toRational_injective
#print axioms numeric_words
#print axioms numeric_coordinates

end Paper7.NativeOrder
