import Paper7.BooleanMultilinear
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps

/-! The actual Boolean evaluation kernel over an arbitrary commutative ring. -/

namespace Paper7.BooleanMultilinear

open MvPolynomial BooleanSection
open scoped BigOperators Classical

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

def booleanIdeal : Ideal (MvPolynomial I R) :=
  Ideal.span (Set.range fun i : I => (X i : MvPolynomial I R)^2-X i)

omit [Fintype I] [DecidableEq I] in
theorem quotient_power (i : I) (n : ℕ) :
    Ideal.Quotient.mk (booleanIdeal (I:=I) (R:=R)) ((X i)^n)=
      if n=0 then 1 else Ideal.Quotient.mk (booleanIdeal (I:=I) (R:=R)) (X i) := by
  let q := Ideal.Quotient.mk (booleanIdeal (I:=I) (R:=R))
  have hi : q (X i)*q (X i)=q (X i) := by
    have h : (X i : MvPolynomial I R)^2-X i∈booleanIdeal :=
      Ideal.subset_span ⟨i,rfl⟩
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
    simpa only [map_sub,map_pow,sub_eq_zero,pow_two] using hz
  induction n with
  | zero => simp
  | succ n hn =>
    change q ((X i)^(n+1))=q (X i)
    rw [pow_succ,map_mul]
    by_cases hz : n=0
    · subst n; simp [q]
    · rw [hn,if_neg hz]
      exact hi

theorem quotient_linearize (P : MvPolynomial I R) :
    Ideal.Quotient.mk booleanIdeal (linearize P)=Ideal.Quotient.mk booleanIdeal P := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  rw [linearize_sum,map_sum]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [linearize_monomial,monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_mul,map_prod]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [quotient_power]
  split_ifs <;> simp

theorem difference_mem (P : MvPolynomial I R) : P-linearize P∈booleanIdeal := by
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact (quotient_linearize P).symm

theorem kernel : RingHom.ker (booleanEval (σ:=I) (R:=R))=booleanIdeal := by
  apply le_antisymm
  · intro P hP
    have he : ∀ u : I → Bool, eval (fun i => bitValue (u i)) P=0 := by
      intro u
      exact congrFun (RingHom.mem_ker.mp hP) u
    have hz : linearize P=0 := by simp [linearize,he]
    simpa only [hz,sub_zero] using difference_mem P
  · apply Ideal.span_le.mpr
    rintro P ⟨i,rfl⟩
    change (X i : MvPolynomial I R)^2-X i∈RingHom.ker booleanEval
    rw [RingHom.mem_ker]
    funext u
    change eval (fun i => bitValue (u i)) ((X i)^2-X i)=0
    simp only [map_sub,map_pow,eval_X]
    cases u i <;> simp [bitValue]

theorem equal_values_iff (P Q : MvPolynomial I R) :
    (∀ u : I → Bool, eval (fun i => bitValue (u i)) P=eval (fun i => bitValue (u i)) Q) ↔
      P-Q∈booleanIdeal := by
  rw [← kernel,RingHom.sub_mem_ker_iff]
  exact funext_iff.symm

theorem unique_representative (P : MvPolynomial I R) :
    ∃! Q : MvPolynomial I R, (∀ i, Q.degreeOf i≤1) ∧ P-Q∈booleanIdeal := by
  refine ⟨linearize P,⟨linearize_degree P,difference_mem P⟩,?_⟩
  intro Q hQ
  apply uniqueness Q (linearize P) hQ.1 (linearize_degree P)
  intro u
  exact ((equal_values_iff P Q).mpr hQ.2 u).symm.trans (value P u).symm

#print axioms quotient_power
#print axioms quotient_linearize
#print axioms difference_mem
#print axioms kernel
#print axioms equal_values_iff
#print axioms unique_representative

end Paper7.BooleanMultilinear
