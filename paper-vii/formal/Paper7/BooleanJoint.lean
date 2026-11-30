import Paper7.BooleanMultilinear

/-! Joint Boolean canonicalization keeps both marker variables and
independent weight variables. It is coefficientwise in the second set,
and hence commutes with reading any first-set coefficient. -/

namespace Paper7.BooleanJoint

open MvPolynomial BooleanSection BooleanMultilinear
open scoped BigOperators Classical

variable {I J R : Type} [Fintype I] [Fintype J] [CommRing R]

omit [Fintype I] in
theorem zero : linearize (0 : MvPolynomial J R)=0 := by
  simp [linearize]

omit [Fintype I] in
theorem add (P Q : MvPolynomial J R) : linearize (P+Q)=linearize P+linearize Q := by
  simp [linearize,add_mul,Finset.sum_add_distrib]

omit [Fintype I] in
theorem mul_const (P : MvPolynomial J R) (r : R) :
    linearize (P*C r)=linearize P*C r := by
  simp only [linearize,map_mul,eval_C,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  ring

noncomputable def lift (P : MvPolynomial I (MvPolynomial J R)) :
    MvPolynomial I (MvPolynomial J R) := Finsupp.mapRange linearize zero P

omit [Fintype I] in
@[simp] theorem coefficient (P : MvPolynomial I (MvPolynomial J R)) (d : I →₀ ℕ) :
    coeff d (lift P)=linearize (coeff d P) := coeff_mapRange _ _ _ _

omit [Fintype I] in
theorem lift_add (P Q : MvPolynomial I (MvPolynomial J R)) : lift (P+Q)=lift P+lift Q := by
  apply MvPolynomial.ext
  intro d
  simp only [coefficient,coeff_add,add]

omit [Fintype I] in
theorem lift_monomial (d : I →₀ ℕ) (Q : MvPolynomial J R) :
    lift (monomial d Q)=monomial d (linearize Q) := by
  apply MvPolynomial.ext
  intro e
  simp only [coefficient,coeff_monomial]
  split_ifs <;> simp_all [zero]

omit [Fintype I] in
theorem lift_degree (P : MvPolynomial I (MvPolynomial J R)) (i : I) :
    (lift P).degreeOf i≤P.degreeOf i := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro d hd
  apply monomial_le_degreeOf
  apply mem_support_iff.mpr
  intro hz
  have hh := mem_support_iff.mp hd
  exact hh (by rw [coefficient,hz,zero])

omit [Fintype I] in
theorem lift_value (P : MvPolynomial I (MvPolynomial J R)) (u : I → Bool) :
    eval (fun i => bitValue (u i)) (lift P)=
      linearize (eval (fun i => bitValue (u i)) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d Q =>
    rw [lift_monomial,eval_monomial,eval_monomial]
    have hb : (d.prod (fun i k => (bitValue (R:=MvPolynomial J R) (u i))^k))=
        C (d.prod (fun i k => (bitValue (R:=R) (u i))^k)) := by
      simp only [Finsupp.prod,map_prod,map_pow]
      apply Finset.prod_congr rfl
      intro i _
      cases u i <;> simp [bitValue]
    rw [hb,mul_const]
  | add P Q hp hq =>
    rw [lift_add,map_add,map_add,hp,hq,add]

noncomputable def joint (P : MvPolynomial I (MvPolynomial J R)) := lift (linearize P)

theorem joint_coefficient (P : MvPolynomial I (MvPolynomial J R)) (d : I →₀ ℕ) :
    coeff d (joint P)=linearize (coeff d (linearize P)) := coefficient _ _

theorem marker_degree (P : MvPolynomial I (MvPolynomial J R)) (i : I) :
    (joint P).degreeOf i≤1 := (lift_degree _ i).trans (linearize_degree P i)

theorem weight_degree (P : MvPolynomial I (MvPolynomial J R)) (d : I →₀ ℕ) (j : J) :
    (coeff d (joint P)).degreeOf j≤1 := by
  rw [joint_coefficient]
  exact linearize_degree _ j

theorem value (P : MvPolynomial I (MvPolynomial J R)) (u : I → Bool) (v : J → Bool) :
    eval (fun j => bitValue (v j)) (eval (fun i => bitValue (u i)) (joint P))=
      eval (fun j => bitValue (v j)) (eval (fun i => bitValue (u i)) P) := by
  rw [joint,lift_value,BooleanMultilinear.value,BooleanMultilinear.value]

omit [Fintype I] [Fintype J] in
theorem commute (P : MvPolynomial I (MvPolynomial J R)) (u : I → Bool) (v : J → Bool) :
    eval (fun j => bitValue (v j)) (eval (fun i => bitValue (u i)) P)=
      eval (fun i => bitValue (u i)) (map (eval (fun j => bitValue (v j))) P) := by
  rw [eval_map,eval₂_comp]
  congr 1
  funext i
  cases h : u i <;> simp [bitValue,h]

omit [Fintype I] [Fintype J] in
theorem map_degree (P : MvPolynomial I (MvPolynomial J R)) (v : J → Bool) (i : I) :
    (map (eval (fun j => bitValue (v j))) P).degreeOf i≤P.degreeOf i := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro d hd
  apply monomial_le_degreeOf
  apply mem_support_iff.mpr
  intro hz
  have hh := mem_support_iff.mp hd
  exact hh (by simp [coeff_map,hz])

theorem uniqueness (P Q : MvPolynomial I (MvPolynomial J R))
    (hp : ∀ i,P.degreeOf i≤1) (hq : ∀ i,Q.degreeOf i≤1)
    (hp' : ∀ d j,(coeff d P).degreeOf j≤1) (hq' : ∀ d j,(coeff d Q).degreeOf j≤1)
    (he : ∀ (u : I → Bool) (v : J → Bool),
      eval (fun j => bitValue (v j)) (eval (fun i => bitValue (u i)) P)=
      eval (fun j => bitValue (v j)) (eval (fun i => bitValue (u i)) Q)) : P=Q := by
  apply MvPolynomial.ext
  intro d
  apply BooleanMultilinear.uniqueness _ _ (hp' d) (hq' d)
  intro v
  have hh : map (eval (fun j => bitValue (v j))) P=map (eval (fun j => bitValue (v j))) Q :=
    BooleanMultilinear.uniqueness _ _ (fun i => (map_degree P v i).trans (hp i))
      (fun i => (map_degree Q v i).trans (hq i))
      (fun u => by rw [← commute,← commute]; exact he u v)
  simpa only [coeff_map] using congrArg (coeff d) hh

theorem canonical (P : MvPolynomial I (MvPolynomial J R)) :
    ∃! Q : MvPolynomial I (MvPolynomial J R),
      (∀ i,Q.degreeOf i≤1) ∧ (∀ d j,(coeff d Q).degreeOf j≤1) ∧
      ∀ (u : I → Bool) (v : J → Bool),
        eval (fun j => bitValue (v j)) (eval (fun i => bitValue (u i)) Q)=
        eval (fun j => bitValue (v j)) (eval (fun i => bitValue (u i)) P) := by
  refine ⟨joint P,⟨marker_degree P,weight_degree P,value P⟩,?_⟩
  intro Q hQ
  exact uniqueness Q (joint P) hQ.1 (marker_degree P) hQ.2.1 (weight_degree P)
    (fun u v => (hQ.2.2 u v).trans (value P u v).symm)

#print axioms joint_coefficient
#print axioms canonical

end Paper7.BooleanJoint
