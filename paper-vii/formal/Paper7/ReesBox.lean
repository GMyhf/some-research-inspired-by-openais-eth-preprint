import Paper7.BoxTop

/-! The corner component is the actual constant term of a regular
polynomial degeneration. The parameter has no unproved limiting oracle. -/

namespace Paper7.ReesBox

open MvPolynomial
open scoped BigOperators Classical

variable {I R : Type*} [Fintype I] [CommRing R]

noncomputable def reverse (P : MvPolynomial I R) (k : ℕ) : Polynomial R :=
  ∑ d∈P.support,Polynomial.C (coeff d P)*Polynomial.X^(Fintype.card I*k-d.degree)

theorem support_bound (P : MvPolynomial I R) (k : ℕ) (hp : ∀ i,P.degreeOf i≤k)
    (d : I →₀ ℕ) (hd : d∈P.support) : d.degree≤Fintype.card I*k := by
  rw [Finsupp.degree_eq_sum]
  calc
    _≤∑ _i : I,k := Finset.sum_le_sum (fun i _ => (monomial_le_degreeOf i hd).trans (hp i))
    _=_ := by simp

theorem constant_coefficient (P : MvPolynomial I R) (k : ℕ) (hp : ∀ i,P.degreeOf i≤k) :
    (reverse P k).coeff 0=coeff (BoxTop.exponent k) P := by
  rw [← BoxTop.coefficient P k hp,BoxTop.collapse_coefficient,reverse,Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Polynomial.coeff_C_mul_X_pow]
  have hb := support_bound P k hp d hd
  have he : 0=Fintype.card I*k-d.degree ↔ d.degree=Fintype.card I*k := by omega
  simp only [he]

theorem at_zero (P : MvPolynomial I R) (k : ℕ) (hp : ∀ i,P.degreeOf i≤k) :
    (reverse P k).eval 0=coeff (BoxTop.exponent k) P := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,constant_coefficient P k hp]

theorem at_unit (P : MvPolynomial I R) (k : ℕ) (hp : ∀ i,P.degreeOf i≤k) (u : Rˣ) :
    (reverse P k).eval (u:R)=(u:R)^(Fintype.card I*k)*eval (fun _ => ((u⁻¹:Rˣ):R)) P := by
  rw [reverse,Polynomial.eval_finset_sum]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finset.prod_pow_eq_pow_sum,← Finsupp.degree_eq_sum]
  have he : Fintype.card I*k-d.degree+d.degree=Fintype.card I*k :=
    Nat.sub_add_cancel (support_bound P k hp d hd)
  have hu : (u:R)^(Fintype.card I*k)*((u⁻¹:Rˣ):R)^d.degree=
      (u:R)^(Fintype.card I*k-d.degree) := by
    rw [← he,pow_add]
    simp [mul_assoc,← mul_pow]
  calc
    _=coeff d P*((u:R)^(Fintype.card I*k)*((u⁻¹:Rˣ):R)^d.degree) := congrArg (coeff d P*·) hu.symm
    _=_ := by ring

#print axioms constant_coefficient
#print axioms at_zero
#print axioms at_unit

end Paper7.ReesBox
