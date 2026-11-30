import Paper7.DegreeComponent

/-! A total integer-valued operation need not be a total coefficient-natural
polynomial operation on arbitrary commutative rings. -/

namespace Paper7.IntegerValuedBoundary

open MvPolynomial

theorem binomial_no_integral_polynomial :
    ¬∃ P : MvPolynomial Unit ℤ, C 2*P=X ()*(X ()-1) := by
  rintro ⟨P,hP⟩
  have hp : C 2*P=X ()^2-X () := by rw [hP]; ring
  have hc := congrArg (coeff (Finsupp.single () 2)) hp
  rw [coeff_C_mul,coeff_sub,coeff_X_pow,coeff_X'] at hc
  norm_num [Finsupp.single_eq_single_iff] at hc
  omega

#print axioms binomial_no_integral_polynomial

end Paper7.IntegerValuedBoundary
