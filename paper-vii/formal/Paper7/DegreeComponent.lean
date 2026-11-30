import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! Translation and finite geometric inversion for an actual homogeneous
polynomial.  The scalar parameter records total degree; no coefficient
oracle is included among the circuit instructions. -/

namespace Paper7.DegreeComponent

open scoped BigOperators
open MvPolynomial

variable {I R : Type*} [CommRing R]

noncomputable def scale : MvPolynomial I R →+* Polynomial (MvPolynomial I R) :=
  eval₂Hom (Polynomial.C.comp C) (fun i => Polynomial.C (X i) * Polynomial.X)

noncomputable def translate (a : I → R) : MvPolynomial I R →+* MvPolynomial I R :=
  eval₂Hom C (fun i => X i + C (a i))

noncomputable def affine (a : I → R) :
    MvPolynomial I R →+* Polynomial (MvPolynomial I R) :=
  eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i)*Polynomial.X+Polynomial.C (C (a i)))

theorem scale_translate (a : I → R) (P : MvPolynomial I R) :
    scale (translate a P) = affine a P := by
  have he : scale.comp (translate a) = affine a := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [scale,translate,affine]
    · intro i
      simp [scale,translate,affine]
  exact DFunLike.congr_fun he P

theorem scale_monomial (s : I →₀ ℕ) (r : R) :
    scale (monomial s r) = Polynomial.C (monomial s r) * Polynomial.X^s.degree := by
  classical
  simp only [scale,eval₂Hom_monomial,RingHom.comp_apply,Finsupp.prod,
    mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod,
    Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc,← map_mul]
  simp only [monomial_eq,Finsupp.prod]
  rfl

theorem scale_coefficient (P : MvPolynomial I R) (n : ℕ) :
    (scale P).coeff n = homogeneousComponent n P := by
  classical
  rw [← P.support_sum_monomial_coeff,map_sum,Polynomial.finset_sum_coeff]
  simp_rw [scale_monomial,Polynomial.coeff_C_mul_X_pow]
  rw [homogeneousComponent_apply]
  simp [Finset.sum_filter,eq_comm]

private theorem prod_top {J S : Type*} [CommRing S]
    (t : Finset J) (f : J → Polynomial S) (b : J → ℕ)
    (hb : ∀ j ∈ t, (f j).natDegree ≤ b j) :
    (∏ j ∈ t, f j).natDegree ≤ ∑ j ∈ t, b j ∧
    (∏ j ∈ t, f j).coeff (∑ j ∈ t, b j) = ∏ j ∈ t, (f j).coeff (b j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    have ht := ih (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    simp only [Finset.prod_insert hj,Finset.sum_insert hj]
    exact ⟨Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (hb j (Finset.mem_insert_self _ _)) ht.1),by
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le
        (hb j (Finset.mem_insert_self _ _)) ht.1,ht.2]⟩

theorem affine_monomial_top (a : I → R) (s : I →₀ ℕ) (r : R) :
    (affine a (monomial s r)).coeff s.degree = monomial s r := by
  classical
  let f (i : I) : Polynomial (MvPolynomial I R) :=
    Polynomial.C (X i)*Polynomial.X+Polynomial.C (C (a i))
  have hf (i : I) : (f i).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact (Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_X_le (R := MvPolynomial I R)))
    · simp
  have hpow (i : I) : (f i^s i).natDegree ≤ s i := by
    exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (s i) (hf i))
  have htop (i : I) : (f i^s i).coeff (s i) = X i^s i := by
    simpa [f] using (Polynomial.coeff_pow_of_natDegree_le (m := s i) (hf i))
  have hh := (prod_top s.support (fun i => f i^s i) s (fun i _ => hpow i)).2
  simp_rw [htop] at hh
  simp only [affine,eval₂Hom_monomial,RingHom.comp_apply,Finsupp.prod]
  change (Polynomial.C (C r) * ∏ i ∈ s.support, f i^s i).coeff s.degree = _
  rw [Polynomial.coeff_C_mul]
  change C r * (∏ i ∈ s.support, f i^s i).coeff (∑ i ∈ s.support, s i) = _
  rw [hh]
  exact monomial_eq.symm

theorem affine_homogeneous_top (a : I → R) (H : MvPolynomial I R) (d : ℕ)
    (hH : H.IsHomogeneous d) : (affine a H).coeff d = H := by
  classical
  conv_lhs => rw [← H.support_sum_monomial_coeff]
  rw [map_sum,Polynomial.finset_sum_coeff]
  conv_rhs => rw [← H.support_sum_monomial_coeff]
  apply Finset.sum_congr rfl
  intro s hs
  have hd : s.degree = d := by
    simpa only [Finsupp.degree_eq_weight_one] using hH (mem_support_iff.mp hs)
  rw [← hd]
  exact affine_monomial_top a s _

theorem affine_constant (a : I → R) (P : MvPolynomial I R) :
    (affine a P).coeff 0 = C (eval a P) := by
  have he : (Polynomial.constantCoeff.comp (affine a)) = C.comp (eval a) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [affine]
    · intro i
      simp [affine]
  exact DFunLike.congr_fun he P

theorem geometric_identity (r : MvPolynomial I R) (n : ℕ) :
    (∑ j ∈ Finset.range n, r^j)*(1-r) = 1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_mul,ih,pow_succ]
    ring

theorem truncated_product (h r : Polynomial (MvPolynomial I R))
    (hr : r.coeff 0 = 0) (d : ℕ) :
    (h*(1-r^(d+1))).coeff d = h.coeff d := by
  have hz : (h*r^(d+1)).coeff d = 0 :=
    Polynomial.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_right
        (pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr hr) (d+1)) h) d (Nat.lt_succ_self d)
  simp only [mul_sub,mul_one,Polynomial.coeff_sub,hz,sub_zero]

variable {F : Type*} [Field F]

/-- The actual translated numerator times a finite geometric sum has exactly
the designated homogeneous component.  A nonvanishing evaluation is the
only point-selection input. -/
theorem geometric_component (A B H : MvPolynomial I F) (a : I → F) (d : ℕ)
    (hH : H.IsHomogeneous d) (hAB : A = H*B) (hB : eval a B ≠ 0) :
    let r := 1-C (eval a B)⁻¹*translate a B
    let Q := C (eval a B)⁻¹*translate a A * ∑ j ∈ Finset.range (d+1), r^j
    homogeneousComponent d Q = H := by
  dsimp only
  let r := 1-C (eval a B)⁻¹*translate a B
  have hr : (scale r).coeff 0 = 0 := by
    simp only [r,map_sub,map_one,map_mul,scale_translate]
    rw [Polynomial.coeff_sub,Polynomial.mul_coeff_zero,affine_constant]
    simp only [scale,eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C_zero,
      Polynomial.coeff_one_zero]
    rw [← map_mul,inv_mul_cancel₀ hB,map_one,sub_self]
  have hq : C (eval a B)⁻¹*translate a A * ∑ j ∈ Finset.range (d+1), r^j =
      translate a H * (1-r^(d+1)) := by
    rw [← geometric_identity r (d+1),hAB,map_mul]
    dsimp [r]
    ring
  rw [← scale_coefficient,hq,map_mul,map_sub,map_one,map_pow]
  rw [truncated_product _ _ hr,scale_translate]
  exact affine_homogeneous_top a H d hH

#print axioms scale_coefficient
#print axioms affine_homogeneous_top
#print axioms affine_constant
#print axioms geometric_component

end Paper7.DegreeComponent
