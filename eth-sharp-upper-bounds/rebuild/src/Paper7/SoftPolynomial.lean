import Paper7.DegreeComponent
import ModelEquivalence
import Mathlib.Combinatorics.Nullstellensatz

/-! Exact softening of a finite equal-cardinality family. The Boolean
case and the full finite-alphabet case have the same ordinary homogeneous
component. All degree bounds are for actual multivariate polynomials. -/

namespace Paper7.SoftPolynomial

open scoped BigOperators Classical
open MvPolynomial

variable {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

noncomputable def term (c : Finset E) (absent : E → MvPolynomial E R) :
    MvPolynomial E R := (∏ e∈c, X e) * ∏ e∈Finset.univ\c, absent e

noncomputable def family (cs : Finset (Finset E)) (absent : E → MvPolynomial E R) :
    MvPolynomial E R := ∑ c∈cs, term c absent

theorem term_component (c : Finset E) (absent : E → MvPolynomial E R)
    (ha : ∀ e, eval (fun _ => 0) (absent e)=1) :
    homogeneousComponent c.card (term c absent)=∏ e∈c, X e := by
  classical
  rw [← DegreeComponent.scale_coefficient]
  have he : DegreeComponent.scale (term c absent)=
      ModelEquivalence.softTerm Finset.univ c (fun e => X e)
        (fun e => DegreeComponent.scale (absent e)) := by
    simp only [term,ModelEquivalence.softTerm,map_mul,map_prod,
      DegreeComponent.scale,eval₂Hom_X']
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro e _
      exact mul_comm _ _
    · rfl
  rw [he,ModelEquivalence.softTerm_coeff_card]
  intro e
  rw [← Polynomial.coeff_zero_eq_eval_zero,DegreeComponent.scale_coefficient,
    homogeneousComponent_zero]
  have hh := ha e
  rw [eval_zero'] at hh
  change C (constantCoeff (absent e))=1
  rw [hh,map_one]

theorem family_component (cs : Finset (Finset E)) (r : ℕ)
    (hr : ∀ c∈cs, c.card=r) (absent : E → MvPolynomial E R)
    (ha : ∀ e, eval (fun _ => 0) (absent e)=1) :
    homogeneousComponent r (family cs absent)=∑ c∈cs, ∏ e∈c, X e := by
  classical
  simp only [family,map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [← hr c hc]
  exact term_component c absent ha

theorem term_degree (c : Finset E) (absent : E → MvPolynomial E R)
    (d : ℕ) (hd : 1≤d)
    (ha : ∀ e i, (absent e).degreeOf i ≤ if e=i then d else 0) (i : E) :
    (term c absent).degreeOf i≤d := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · letI := hR
    rw [Subsingleton.elim (term c absent) 0]
    simp
  letI := hR
  apply (degreeOf_mul_le _ _ _).trans
  have hleft : (∏ e∈c, (X e : MvPolynomial E R)).degreeOf i ≤ if i∈c then 1 else 0 := by
    apply (degreeOf_prod_le i c _).trans
    calc
      _ ≤ ∑ e∈c, if e=i then 1 else 0 := Finset.sum_le_sum (fun e _ => by
        by_cases he : e=i
        · subst e; simp [degreeOf_X]
        · simp [degreeOf_X,he,Ne.symm he])
      _ = _ := by simp
  have hright : (∏ e∈Finset.univ\c, absent e).degreeOf i ≤ if i∈c then 0 else d := by
    apply (degreeOf_prod_le i (Finset.univ\c) _).trans
    calc
      _ ≤ ∑ e∈Finset.univ\c, if e=i then d else 0 :=
        Finset.sum_le_sum (fun e _ => ha e i)
      _ = _ := by simp
  have hh := Nat.add_le_add hleft hright
  by_cases hi : i∈c <;> simp [hi] at hh ⊢ <;> omega

theorem family_degree (cs : Finset (Finset E)) (absent : E → MvPolynomial E R)
    (d : ℕ) (hd : 1≤d)
    (ha : ∀ e i, (absent e).degreeOf i ≤ if e=i then d else 0) (i : E) :
    (family cs absent).degreeOf i≤d := by
  classical
  exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le (fun c hc => term_degree c absent d hd ha i))

noncomputable def nonzeroSupport (x : E → R) : Finset E := Finset.univ.filter (fun e => x e≠0)

theorem term_value (c : Finset E) (absent : E → MvPolynomial E R) (x : E → R)
    (ha : ∀ e, eval x (absent e)=if x e=0 then 1 else 0) :
    eval x (term c absent)=if nonzeroSupport x=c then ∏ e∈c, x e else 0 := by
  classical
  simp only [term,map_mul,map_prod,eval_X]
  by_cases he : nonzeroSupport x=c
  · rw [if_pos he]
    have hp : (∏ e∈Finset.univ\c, eval x (absent e))=1 := by
      apply Finset.prod_eq_one
      intro e he'
      have hn : x e=0 := by
        by_contra hn
        have hm : e∈nonzeroSupport x := by simp [nonzeroSupport,hn]
        rw [he] at hm
        exact (Finset.mem_sdiff.mp he').2 hm
      simp [ha,hn]
    rw [hp,mul_one]
  · rw [if_neg he]
    by_cases hsub : c⊆nonzeroSupport x
    · have hn : ¬ nonzeroSupport x⊆c := fun h => he (Finset.Subset.antisymm h hsub)
      obtain ⟨e,hs,hc⟩ := Finset.not_subset.mp hn
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (show e∈Finset.univ\c by simp [hc])
      have hx : x e≠0 := (Finset.mem_filter.mp hs).2
      simp [ha,hx]
    · obtain ⟨e,hc,hs⟩ := Finset.not_subset.mp hsub
      have hx : x e=0 := by simpa [nonzeroSupport] using hs
      rw [Finset.prod_eq_zero hc hx,zero_mul]

theorem family_value (cs : Finset (Finset E)) (absent : E → MvPolynomial E R)
    (x : E → R) (ha : ∀ e, eval x (absent e)=if x e=0 then 1 else 0) :
    eval x (family cs absent)=
      if nonzeroSupport x∈cs then ∏ e∈nonzeroSupport x, x e else 0 := by
  classical
  simp only [family,map_sum]
  simp_rw [term_value _ _ _ ha]
  simp

variable {F : Type*} [Field F]

noncomputable def zeroIndicator (S : Finset F) (e : E) : MvPolynomial E F :=
  ∏ a∈S.erase 0, (1-C a⁻¹*X e)

omit [Fintype E] [DecidableEq E] in
theorem zeroIndicator_value (S : Finset F) (e : E) (x : E → F) (hx : x e∈S) :
    eval x (zeroIndicator S e)=if x e=0 then 1 else 0 := by
  classical
  simp only [zeroIndicator,map_prod,map_sub,map_one,map_mul,eval_C,eval_X]
  by_cases he : x e=0
  · simp [he]
  · rw [if_neg he]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨he,hx⟩)
    rw [inv_mul_cancel₀ he,sub_self]

omit [Fintype E] [DecidableEq E] in
theorem zeroIndicator_zero (S : Finset F) (e : E) :
    eval (fun _ => 0) (zeroIndicator S e)=1 := by
  classical
  simp [zeroIndicator]

omit [Fintype E] in
theorem zeroIndicator_degree (S : Finset F) (e i : E) :
    (zeroIndicator S e).degreeOf i ≤ if e=i then (S.erase 0).card else 0 := by
  classical
  apply (degreeOf_prod_le i (S.erase 0) _).trans
  calc
    _ ≤ ∑ _a∈S.erase 0, if e=i then 1 else 0 := by
      apply Finset.sum_le_sum
      intro a _
      apply (degreeOf_sub_le _ _ _).trans
      apply max_le
      · rw [← C_1,degreeOf_C]; exact Nat.zero_le _
      · apply (degreeOf_C_mul_le _ _ _).trans
        by_cases he : e=i
        · subst e; simp [degreeOf_X]
        · simp [degreeOf_X,he,Ne.symm he]
    _ = _ := by split_ifs <;> simp_all

theorem full_grid (S : Finset F) (hzero : (0:F)∈S) (hcard : 2≤S.card)
    (cs : Finset (Finset E)) :
    (∀ i, (family cs (zeroIndicator S)).degreeOf i<S.card) ∧
    (∀ x : E → F, (∀ i, x i∈S) → eval x (family cs (zeroIndicator S))=
      if nonzeroSupport x∈cs then ∏ e∈nonzeroSupport x, x e else 0) ∧
    (∀ P : MvPolynomial E F, (∀ i, P.degreeOf i<S.card) →
      (∀ x : E → F, (∀ i, x i∈S) → eval x P=
        if nonzeroSupport x∈cs then ∏ e∈nonzeroSupport x, x e else 0) →
        P=family cs (zeroIndicator S)) := by
  classical
  have hd (i : E) : (family cs (zeroIndicator S)).degreeOf i<S.card := by
    have hh := family_degree cs (zeroIndicator S) (S.erase 0).card
      (by rw [Finset.card_erase_of_mem hzero]; omega) (zeroIndicator_degree S) i
    rw [Finset.card_erase_of_mem hzero] at hh
    omega
  refine ⟨hd,fun x hx => family_value cs _ x (fun e => zeroIndicator_value S e x (hx e)),?_⟩
  intro P hp hv
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (P-family cs (zeroIndicator S)) (fun _ => S)
  · intro i
    exact (degreeOf_sub_le _ _ _).trans_lt (max_lt (hp i) (hd i))
  · intro x hx
    rw [map_sub,hv x hx,family_value cs _ x (fun e => zeroIndicator_value S e x (hx e)),sub_self]

#print axioms family_component
#print axioms term_degree
#print axioms family_degree
#print axioms family_value
#print axioms zeroIndicator_degree
#print axioms full_grid

end Paper7.SoftPolynomial
