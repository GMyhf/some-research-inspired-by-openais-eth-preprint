import Paper7.ScaledPins

/-! The optimal number of numerical scales, including failure on every
available nonzero element of a small finite field. -/

namespace Paper7.BlockCover

open scoped BigOperators
open MvPolynomial TreeDescent

variable {B : Type} {F : Type*} [Fintype B] [DecidableEq B] [Field F]

noncomputable def sharpPolynomial (z : B → Bool) (i : B) (S : Finset F) :
    MvPolynomial (Vars B) F :=
  monomial (exponent z) 1 * ∏ t ∈ S, (X (i,z i)-C t)

omit [DecidableEq B] in
theorem sharp_cover (z : B → Bool) (i : B) (S : Finset F) :
    Covers Finset.univ (sharpPolynomial z i S) := by
  classical
  have hm : Covers Finset.univ (monomial (exponent z) (1:F)) := by
    intro d hd j _
    have he : d=exponent z := by simpa [support_monomial,eq_comm] using hd
    subst d
    rw [exponent_mass]
    omega
  simpa only [Finset.union_empty] using hm.mul (covers_empty (∏ t ∈ S, (X (i,z i)-C t)))

omit [DecidableEq B] in
theorem sharp_degree (z : B → Bool) (i : B) (S : Finset F) :
    (sharpPolynomial z i S).totalDegree ≤ Fintype.card B+S.card := by
  apply (totalDegree_mul _ _).trans
  have hm : (monomial (exponent z) (1:F)).totalDegree=Fintype.card B := by
    rw [totalDegree_monomial _ one_ne_zero]
    exact exponent_degree z
  rw [hm]
  apply Nat.add_le_add_left
  apply (totalDegree_finset_prod S _).trans
  calc
    _ ≤ ∑ _t ∈ S, 1 := Finset.sum_le_sum (fun t _ =>
      (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _))
    _ = S.card := by simp

omit [DecidableEq B] in
theorem ray_selected_monomial (z : B → Bool) :
    ray (R := F) z (monomial (exponent z) 1)=Polynomial.X^Fintype.card B := by
  classical
  rw [monomial_exponent,map_mul,map_prod,ray_C]
  simp [ray_X,pin]

omit [DecidableEq B] in
theorem ray_sharp_selected (z : B → Bool) (i : B) (S : Finset F) :
    ray z (sharpPolynomial z i S) =
      Polynomial.X^Fintype.card B * ∏ t ∈ S, (Polynomial.X-Polynomial.C t) := by
  rw [sharpPolynomial,map_mul,ray_selected_monomial,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  rw [map_sub,ray_X,ray_C]
  simp [pin]

omit [DecidableEq B] in
theorem ray_sharp_other (z w : B → Bool) (hzw : z≠w) (i : B) (S : Finset F) :
    ray w (sharpPolynomial z i S)=0 := by
  classical
  rw [sharpPolynomial,map_mul,monomial_exponent,map_mul,map_prod,ray_C]
  obtain ⟨j,hj⟩ : ∃ j, z j≠w j := by simpa [funext_iff] using hzw
  have hz : (∏ j : B, ray w (X (j,z j) : MvPolynomial (Vars B) F))=0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ray_X,pin,hj])
  rw [hz,mul_zero,zero_mul]

omit [DecidableEq B] in
theorem sharp_samples_zero (z : B → Bool) (i : B) (S : Finset F)
    (w : B → Bool) (t : F) (ht : t∈S) :
    eval (fun ib => t*pin w ib) (sharpPolynomial z i S)=0 := by
  rw [← ray_eval]
  by_cases hzw : z=w
  · subst w
    rw [ray_sharp_selected,Polynomial.eval_mul,Polynomial.eval_prod]
    have hp : (∏ u ∈ S, (Polynomial.X-Polynomial.C u).eval t)=0 :=
      Finset.prod_eq_zero ht (by simp)
    rw [hp,mul_zero]
  · rw [ray_sharp_other z w hzw,Polynomial.eval_zero]

omit [DecidableEq B] in
theorem sharp_component_nonzero (z : B → Bool) (i : B) (S : Finset F)
    (hS : ∀ t ∈ S, t≠0) :
    homogeneousComponent (Fintype.card B) (sharpPolynomial z i S)≠0 := by
  intro hz
  have he := congrArg (eval (pin z)) hz
  rw [map_zero,← ray_coefficient,ray_sharp_selected,
    Polynomial.coeff_X_pow_mul',if_pos (le_refl _),Nat.sub_self] at he
  have hp : (∏ t ∈ S, (Polynomial.X-Polynomial.C t)).coeff 0=∏ t ∈ S, -t := by
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_prod]
    simp
  rw [hp] at he
  exact (Finset.prod_ne_zero_iff.mpr (fun t ht => neg_ne_zero.mpr (hS t ht))) he

/- One fewer scale can fail for the same cover and degree promises. The
counterexample is an explicit product of r+|S| linear factors. -/
omit [DecidableEq B] in
theorem scale_count_sharp (i : B) (z : B → Bool) (D : ℕ)
    (hD : Fintype.card B ≤ D) (S : Finset F) (hS : ∀ t∈S, t≠0)
    (hcard : S.card ≤ D-Fintype.card B) :
    ∃ P : MvPolynomial (Vars B) F,
      Covers Finset.univ P ∧ P.totalDegree ≤ D ∧
      (∀ w t, t∈S → eval (fun ib => t*pin w ib) P=0) ∧
      homogeneousComponent (Fintype.card B) P≠0 := by
  refine ⟨sharpPolynomial z i S,sharp_cover z i S,?_,sharp_samples_zero z i S,
    sharp_component_nonzero z i S hS⟩
  exact (sharp_degree z i S).trans (by omega)

#print axioms sharp_cover
#print axioms sharp_samples_zero
#print axioms sharp_component_nonzero
#print axioms scale_count_sharp

end Paper7.BlockCover
