import Paper7.BooleanSection
import Paper7.SoftPolynomial

/-! Canonical Boolean multilinearization over every commutative ring,
including rings with zero divisors and characteristic two. -/

namespace Paper7.BooleanMultilinear

open MvPolynomial BooleanSection
open scoped BigOperators Classical

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

noncomputable def linearize (P : MvPolynomial I R) : MvPolynomial I R :=
  ∑ u : I → Bool, C (eval (fun i => bitValue (u i)) P)*selector u

theorem linearize_sum {A : Type*} (s : Finset A) (f : A → MvPolynomial I R) :
    linearize (∑ a∈s, f a)=∑ a∈s, linearize (f a) := by
  simp only [linearize,map_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem linearize_monomial (d : I →₀ ℕ) (r : R) :
    linearize (monomial d r)=C r * ∏ i : I, if d i=0 then 1 else X i := by
  have he (u : I → Bool) :
      C (eval (fun i => bitValue (u i)) (monomial d r))*selector u=
        C r * ∏ i : I, C ((bitValue (R:=R) (u i))^(d i))*(if u i then X i else 1-X i) := by
    simp only [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_mul,map_prod,selector,mul_assoc]
    rw [Finset.prod_mul_distrib]
  rw [linearize]
  simp_rw [he]
  rw [← Finset.mul_sum]
  apply congrArg (C r * ·)
  rw [← (Fintype.prod_sum (fun (i : I) (b : Bool) =>
    C ((bitValue (R:=R) b)^(d i))*(if b then (X i : MvPolynomial I R) else 1-X i)))]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : d i=0
  · simp [h]
  · simp [h,bitValue,zero_pow h]

theorem selector_degree (u : I → Bool) (i : I) : (selector (R:=R) u).degreeOf i≤1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · letI := hR
    rw [Subsingleton.elim (selector (R:=R) u) 0]
    simp
  letI := hR
  apply (degreeOf_prod_le i Finset.univ _).trans
  calc
    _≤∑ j : I, if j=i then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      have hX : (X j : MvPolynomial I R).degreeOf i ≤ if j=i then 1 else 0 := by
        simp [degreeOf_X,eq_comm]
      cases h : u j
      · simp only [Bool.false_eq_true,if_false]
        apply (degreeOf_sub_le _ _ _).trans
        apply max_le _ hX
        rw [← C_1,degreeOf_C]
        exact Nat.zero_le _
      · simpa only [h,if_true] using hX
    _=1 := by simp

theorem linearize_degree (P : MvPolynomial I R) (i : I) : (linearize P).degreeOf i≤1 := by
  apply (degreeOf_sum_le i Finset.univ _).trans
  apply Finset.sup_le
  intro u _
  exact (degreeOf_C_mul_le _ _ _).trans (selector_degree u i)

theorem fixed (P : MvPolynomial I R) (hd : ∀ i, P.degreeOf i≤1) : linearize P=P := by
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  rw [linearize_sum]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  apply Finset.sum_congr rfl
  intro d hd'
  rw [linearize_monomial,monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply congrArg (C (coeff d P) * ·)
  apply Finset.prod_congr rfl
  intro i _
  have hi := (monomial_le_degreeOf i hd').trans (hd i)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h | h <;> simp [h]

theorem value (P : MvPolynomial I R) (u : I → Bool) :
    eval (fun i => bitValue (u i)) (linearize P)=eval (fun i => bitValue (u i)) P := by
  simp only [linearize,map_sum,map_mul,eval_C]
  have hs (v : I → Bool) : eval (fun i => bitValue (u i)) (selector (R:=R) v)=
      if v=u then 1 else 0 := eval_selector v u
  simp_rw [hs]
  simp

theorem uniqueness (P Q : MvPolynomial I R)
    (hp : ∀ i, P.degreeOf i≤1) (hq : ∀ i, Q.degreeOf i≤1)
    (he : ∀ u : I → Bool, eval (fun i => bitValue (u i)) P=eval (fun i => bitValue (u i)) Q) : P=Q := by
  rw [← fixed P hp,← fixed Q hq]
  simp only [linearize,he]

theorem canonical (P : MvPolynomial I R) :
    ∃! Q : MvPolynomial I R, (∀ i, Q.degreeOf i≤1) ∧
      ∀ u : I → Bool, eval (fun i => bitValue (u i)) Q=eval (fun i => bitValue (u i)) P := by
  refine ⟨linearize P,⟨linearize_degree P,value P⟩,?_⟩
  intro Q hQ
  exact uniqueness Q (linearize P) hQ.1 (linearize_degree P) (fun u => (hQ.2 u).trans (value P u).symm)

theorem unqueried_indicator [Nontrivial R] (queries : Finset (I → Bool)) (u : I → Bool)
    (hu : u∉queries) :
    (selector (R:=R) u)≠0 ∧ (∀ i, (selector (R:=R) u).degreeOf i≤1) ∧
      ∀ v∈queries, eval (fun i => bitValue (v i)) (selector (R:=R) u)=0 := by
  refine ⟨?_,selector_degree u,?_⟩
  · intro hz
    have h := eval_selector (R:=R) u u
    rw [hz,map_zero] at h
    simp at h
  · intro v hv
    have hn : u≠v := fun h => hu (h ▸ hv)
    simpa [hn] using eval_selector (R:=R) u v

#print axioms linearize_monomial
#print axioms linearize_degree
#print axioms fixed
#print axioms value
#print axioms uniqueness
#print axioms canonical
#print axioms unqueried_indicator

end Paper7.BooleanMultilinear
