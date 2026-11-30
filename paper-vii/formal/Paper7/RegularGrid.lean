/-
The finite-variable induction below adapts Antoine Chambert-Loir's
Mathlib/Combinatorics/Nullstellensatz.lean (2024, Apache 2.0).
The new scalar argument uses a regular Vandermonde determinant, so no
domain or field hypothesis is needed.
-/
import Paper7.FinitePrecisionNativeProbes
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Regular.Pow

namespace Paper7.RegularGrid

open Polynomial Matrix MvPolynomial Finsupp Function
open scoped Polynomial BigOperators Classical

variable {R : Type*} [CommRing R]

theorem determinant_regular {n : ℕ} (node : Fin n → R)
    (h : ∀ i j, i≠j → IsLeftRegular (node i-node j)) :
    IsLeftRegular (vandermonde node).det := by
  rw [det_vandermonde]
  apply IsLeftRegular.prod
  intro i _
  apply IsLeftRegular.prod
  intro j hj
  exact h j i (Finset.mem_Ioi.mp hj).ne'

theorem univariate_nodes {n : ℕ} (node : Fin n → R)
    (h : ∀ i j, i≠j → IsLeftRegular (node i-node j))
    (P : R[X]) (hp : P.natDegree<n) (hz : ∀ i, P.eval (node i)=0) : P=0 := by
  have he : (vandermonde node).mulVec (fun j => P.coeff j)=0 := by
    rw [NativeProbes.evaluate_vector _ _ hp]
    exact funext hz
  have hh := congrArg (fun v => (vandermonde node).adjugate.mulVec v) he
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at hh
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k<n
  · apply determinant_regular node h
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero] using
      congrFun hh ⟨k,hk⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem univariate (P : R[X]) (S : Finset R)
    (hr : ∀ a∈S, ∀ b∈S, a≠b → IsLeftRegular (a-b))
    (hp : P.natDegree<S.card) (hz : ∀ a∈S, P.eval a=0) : P=0 := by
  let e := S.equivFin.symm
  refine univariate_nodes (fun i => (e i : R)) ?_ P hp ?_
  · intro i j hij
    apply hr _ (e i).property _ (e j).property
    intro he
    apply hij
    exact e.injective (Subtype.ext he)
  · intro i
    exact hz _ (e i).property

theorem zero {I : Type*} [Finite I] (P : MvPolynomial I R) (S : I → Finset R)
    (hr : ∀ i, ∀ a∈S i, ∀ b∈S i, a≠b → IsLeftRegular (a-b))
    (hd : ∀ i, P.degreeOf i<(S i).card)
    (he : ∀ x : I → R, (∀ i, x i∈S i) → MvPolynomial.eval x P=0) : P=0 := by
  induction I using Finite.induction_empty_option with
  | @of_equiv I J e ih =>
    suffices MvPolynomial.rename e.symm P=0 by
      have hi := MvPolynomial.rename_injective (R:=R) e.symm e.symm.injective
      exact hi (by simpa using this)
    apply ih _ (fun i => S (e i)) (fun i => hr (e i))
    · intro i
      convert hd (e i)
      conv_lhs => rw [← e.symm_apply_apply i,degreeOf_rename_of_injective e.symm.injective]
    · intro x hx
      simp only [MvPolynomial.eval_rename]
      apply he
      intro i
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hx (e.symm i)
  | h_empty =>
    have hc : P=MvPolynomial.C (constantCoeff P) := by
      ext m
      have hm : m=0 := by ext i; exact PEmpty.elim i
      simp [hm,← constantCoeff_eq]
    specialize he default (fun i => PEmpty.elim i)
    rw [hc,MvPolynomial.eval_C] at he
    rw [hc,he,MvPolynomial.C_0]
  | @h_option I _ ih =>
    set Q := optionEquivLeft R I P with hQ
    suffices Q=0 by
      rw [← AlgEquiv.symm_apply_apply (optionEquivLeft R I) P,← hQ,this,map_zero]
    have he' (x : I → R) (hx : ∀ i, x i∈S (some i)) :
        Polynomial.map (MvPolynomial.eval x) Q=0 := by
      apply univariate _ (S none) (hr none)
      · apply lt_of_le_of_lt _ (hd none)
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd'
        simp only [hQ]
        rw [MvPolynomial.coeff_eval_eq_eval_coeff]
        convert map_zero (MvPolynomial.eval x)
        ext m
        simp only [MvPolynomial.coeff_zero]
        set n := (embDomain Function.Embedding.some m).update none d with hn
        rw [eq_option_embedding_update_none_iff] at hn
        rw [← hn.1,← hn.2,optionEquivLeft_coeff_coeff]
        by_contra hm
        apply not_le.mpr hd'
        rw [MvPolynomial.degreeOf_eq_sup]
        rw [← ne_eq,← MvPolynomial.mem_support_iff] at hm
        convert Finset.le_sup hm
        exact hn.1.symm
      · intro y hy
        rw [← optionEquivLeft_elim_eval]
        apply he
        simp only [Option.forall,Option.elim_none,hy,Option.elim_some,hx,implies_true,and_self]
    ext m d
    simp only [Polynomial.coeff_zero,MvPolynomial.coeff_zero]
    suffices Q.coeff m=0 by simp only [this,MvPolynomial.coeff_zero]
    apply ih _ (fun i => S (some i)) (fun i => hr (some i))
    · intro i
      apply lt_of_le_of_lt _ (hd (some i))
      simp only [degreeOf_eq_sup,Finset.sup_le_iff,MvPolynomial.mem_support_iff,ne_eq]
      intro e he''
      set n := (embDomain Function.Embedding.some e).update none m with hn
      rw [eq_option_embedding_update_none_iff] at hn
      rw [hQ,← hn.1,← hn.2,optionEquivLeft_coeff_coeff,← ne_eq,← MvPolynomial.mem_support_iff] at he''
      convert Finset.le_sup he''
      rw [← hn.2,some_apply]
    · intro x hx
      specialize he' x hx
      rw [Polynomial.ext_iff] at he'
      simpa only [Polynomial.coeff_map,Polynomial.coeff_zero] using he' m

theorem injectivity {I : Type*} [Finite I] (P Q : MvPolynomial I R) (S : I → Finset R)
    (hr : ∀ i, ∀ a∈S i, ∀ b∈S i, a≠b → IsLeftRegular (a-b))
    (hd : ∀ i, (P-Q).degreeOf i<(S i).card)
    (he : ∀ x : I → R, (∀ i, x i∈S i) → MvPolynomial.eval x P=MvPolynomial.eval x Q) : P=Q := by
  apply sub_eq_zero.mp
  apply zero (P-Q) S hr hd
  intro x hx
  rw [map_sub,he x hx,sub_self]

#print axioms determinant_regular
#print axioms univariate
#print axioms zero
#print axioms injectivity

end Paper7.RegularGrid
