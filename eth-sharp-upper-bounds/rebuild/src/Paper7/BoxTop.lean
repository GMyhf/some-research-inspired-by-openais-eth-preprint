import Paper7.BooleanMultilinear

/-! The coefficient at the corner of a rectangular degree box is an
actual univariate component after identifying the marker variables. -/

namespace Paper7.BoxTop

open MvPolynomial
open scoped BigOperators Classical

variable {I R : Type*} [Fintype I] [CommRing R]

noncomputable def exponent (k : ℕ) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => k)

@[simp] theorem exponent_apply (k : ℕ) (i : I) : exponent k i=k := rfl

noncomputable def collapse : MvPolynomial I R →+* Polynomial R :=
  eval₂Hom Polynomial.C (fun _ => Polynomial.X)

omit [Fintype I] in
theorem collapse_monomial (d : I →₀ ℕ) (r : R) :
    collapse (monomial d r)=Polynomial.C r*Polynomial.X^d.degree := by
  simp only [collapse,eval₂Hom_monomial,Finsupp.prod,Finset.prod_pow_eq_pow_sum,Finsupp.degree]

omit [Fintype I] in
theorem collapse_coefficient (P : MvPolynomial I R) (n : ℕ) :
    (collapse P).coeff n=∑ d∈P.support, if d.degree=n then coeff d P else 0 := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  rw [map_sum,Polynomial.finset_sum_coeff]
  simp only [collapse_monomial,Polynomial.coeff_C_mul_X_pow,eq_comm]

theorem maximal_degree_iff (d : I →₀ ℕ) (k : ℕ) (hd : ∀ i,d i≤k) :
    d.degree=Fintype.card I*k ↔ d=exponent k := by
  constructor
  · intro h
    have hs : (∑ i, d i)=∑ _i : I,k := by simpa only [Finsupp.degree_eq_sum,
      Finset.sum_const,Finset.card_univ,smul_eq_mul] using h
    ext i
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hd j)).mp hs i (Finset.mem_univ i)
  · rintro rfl
    simp [Finsupp.degree_eq_sum]

theorem coefficient (P : MvPolynomial I R) (k : ℕ) (hP : ∀ i,P.degreeOf i≤k) :
    (collapse P).coeff (Fintype.card I*k)=coeff (exponent k) P := by
  rw [collapse_coefficient]
  calc
    _=∑ d∈P.support, if d=exponent k then coeff d P else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [maximal_degree_iff d k (fun i => (monomial_le_degreeOf i hd).trans (hP i))]
    _=coeff (exponent k) P := by
      by_cases h : exponent k∈P.support
      · simp [h]
      · simp only [mem_support_iff,not_not] at h
        simp [h]

#print axioms collapse_monomial
#print axioms collapse_coefficient
#print axioms maximal_degree_iff
#print axioms coefficient

end Paper7.BoxTop
