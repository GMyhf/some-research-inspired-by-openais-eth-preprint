import Paper7.AlgebraWordReduction
import Paper7.AlgebraJet
import Paper7.MainReconstruction

/-! The original finite-word quotient of the integral jet algebra
is canonically the jet of the finite-word coefficient algebra.
The identification preserves every original retained coefficient. -/
namespace Paper7.NativeWordJet
open Polynomial NativeWords MainReconstruction
open scoped Polynomial

variable (A:Type) [CommRing A]

theorem mapped_modulus (w ell:ℕ):
    (NativeWords.modulus A w).map (AdjoinRoot.of ((X:A[X])^ell))=
      NativeWords.modulus (Jet A ell) w:=by
  simp only [NativeWords.modulus,Ideal.map_span,Set.image_singleton,map_pow,map_ofNat]

noncomputable def equiv (w ell:ℕ):NativeWords.Word (Jet A ell) w≃+*Jet (NativeWords.Word A w) ell:=
  ((Ideal.quotEquivOfEq (mapped_modulus A w ell).symm).trans
    (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (NativeWords.modulus A w) ((X:A[X])^ell))).trans
    (Ideal.quotEquivOfEq (by simp only [Polynomial.map_pow,Polynomial.map_X]))

theorem reduced_polynomial (w ell:ℕ) (q:A[X]):
    equiv A w ell (NativeWords.reduce (Jet A ell) w (takeJet ell q))=
      takeJet ell (q.map (NativeWords.reduce A w)):=by
  simp only [equiv,NativeWords.reduce,takeJet,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot_mk_of]
  rfl

theorem retained (w ell:ℕ) (x:Jet A ell) (j:Fin ell):
    readJet ell j (equiv A w ell (NativeWords.reduce (Jet A ell) w x))=
      NativeWords.reduce A w (readJet ell j x):=by
  obtain ⟨q,rfl⟩:=AdjoinRoot.mk_surjective x
  change readJet ell j (equiv A w ell (NativeWords.reduce (Jet A ell) w (takeJet ell q)))=
    NativeWords.reduce A w (readJet ell j (takeJet ell q))
  rw [reduced_polynomial,read_take,read_take,Polynomial.coeff_map]

#print axioms equiv
#print axioms reduced_polynomial
#print axioms retained
end Paper7.NativeWordJet
