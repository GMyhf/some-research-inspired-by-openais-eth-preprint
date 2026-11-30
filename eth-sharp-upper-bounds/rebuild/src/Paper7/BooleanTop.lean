import Paper7.BoxTop

/-! The signed Boolean-sum identity is proved for the actual top
coefficient of the canonical polynomial, in every characteristic. -/

namespace Paper7.BooleanTop

open MvPolynomial BooleanSection
open scoped BigOperators Classical

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

noncomputable def sign (u : I → Bool) : R := ∏ i, if u i then 1 else -1

omit [DecidableEq I] in
theorem sign_square (u : I → Bool) : sign (R:=R) u*sign u=1 := by
  rw [sign,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases u i <;> simp

theorem selector_top (u : I → Bool) :
    coeff (BoxTop.exponent 1) (selector (R:=R) u)=sign u := by
  rw [← BoxTop.coefficient _ 1 (BooleanMultilinear.selector_degree u)]
  simp only [Nat.mul_one,BoxTop.collapse,selector,map_prod]
  have hf (i : I) :
      (if u i then (Polynomial.X : Polynomial R) else 1-Polynomial.X).natDegree≤1 := by
    cases u i
    · exact (Polynomial.natDegree_sub_le (1 : Polynomial R) Polynomial.X).trans
        (by simp [Polynomial.natDegree_X_le])
    · exact Polynomial.natDegree_X_le
  simp only [apply_ite,map_sub,map_one,eval₂Hom_X']
  have hh := Polynomial.coeff_prod_of_natDegree_le
    (s:=Finset.univ) (fun i : I => if u i then (Polynomial.X : Polynomial R) else 1-Polynomial.X)
      1 (fun i _ => hf i)
  calc
    _=∏ i : I, (if u i then (Polynomial.X : Polynomial R) else 1-Polynomial.X).coeff 1 := by
      simpa only [Finset.card_univ,Nat.mul_one] using hh
    _=_ := by
      apply Finset.prod_congr rfl
      intro i _
      cases u i <;> simp [Polynomial.coeff_X,Polynomial.coeff_one]

theorem linearize_top (P : MvPolynomial I R) :
    coeff (BoxTop.exponent 1) (BooleanMultilinear.linearize P)=
      ∑ u : I → Bool, sign u*eval (fun i => bitValue (u i)) P := by
  simp only [BooleanMultilinear.linearize,coeff_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [coeff_C_mul,selector_top,mul_comm]

theorem signed_values (P : MvPolynomial I R) (f : (I → Bool) → R)
    (hP : ∀ u, eval (fun i => bitValue (u i)) P=sign u*f u) :
    coeff (BoxTop.exponent 1) (BooleanMultilinear.linearize P)=∑ u,f u := by
  rw [linearize_top]
  simp_rw [hP,← mul_assoc,sign_square,one_mul]

#print axioms sign_square
#print axioms selector_top
#print axioms linearize_top
#print axioms signed_values

end Paper7.BooleanTop
