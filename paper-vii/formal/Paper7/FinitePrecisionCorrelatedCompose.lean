import Paper7.FinitePrecisionCorrelatedDegree
import Paper7.FinitePrecisionCorrelatedLattice

/-! Substituting the common integral lattice basis costs its rational
degree, independently of coefficient heights or the number of gates. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu NativeCauchy
open scoped BigOperators

variable {I J S A B : Type} [CommRing A] [CommRing B]

theorem aeval_point (g : J→S→A) (P : MvPolynomial J A) (s : S) :
    (aeval g P) s=eval (fun j=>g j s) P := by
  induction P using MvPolynomial.induction_on with
  | C c=>simp
  | add P Q hP hQ=>simp only [map_add,Pi.add_apply,hP,hQ]
  | mul_X P j hP=>simp only [map_mul,aeval_X,eval_X,Pi.mul_apply,hP]

theorem substitute_monomial (φ : A→+*B) (Q : J→MvPolynomial I B) (D : ℕ)
    (hQ : ∀j,(Q j).totalDegree ≤ D) (m : J→₀ℕ) (c : A) :
    (eval₂Hom (C.comp φ) Q (monomial m c)).totalDegree ≤ m.sum (fun _ e=>e)*D := by
  classical
  rw [coe_eval₂Hom,eval₂_monomial]
  apply (totalDegree_mul _ _).trans
  rw [RingHom.comp_apply,totalDegree_C,zero_add]
  change (∏j∈m.support,(Q j)^(m j)).totalDegree ≤ (∑j∈m.support,m j)*D
  apply (totalDegree_finset_prod _ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _=>(totalDegree_pow _ _).trans
    (by simpa only [mul_comm] using Nat.mul_le_mul_left (m j) (hQ j))

theorem substitute_degree (φ : A→+*B) (Q : J→MvPolynomial I B) (D : ℕ)
    (hQ : ∀j,(Q j).totalDegree ≤ D) (P : MvPolynomial J A) :
    (eval₂Hom (C.comp φ) Q P).totalDegree ≤ P.totalDegree*D := by
  classical
  nth_rw 1 [P.as_sum]
  rw [map_sum]
  exact totalDegree_finsetSum_le fun m hm=>(substitute_monomial φ Q D hQ m _).trans
    (Nat.mul_le_mul_right D (le_totalDegree hm))

variable [Fintype I] [Fintype S] (raw : I→S→Base)

noncomputable def basisAlgebra (D : ℕ) : Subalgebra Base (S→Base) :=
  Algebra.adjoin Base (Set.range (generator raw D))

omit [Fintype I] in
theorem lattice_in_algebra (D : ℕ) {v : S→Base} (hv : v∈integralSpace raw D) :
    v∈basisAlgebra raw D := by
  classical
  obtain ⟨c,hc⟩ := common_span raw D v hv
  have he : v=∑j,(fun _ : S=>c j)*generator raw D j := by
    funext s
    simpa only [Finset.sum_apply,Pi.mul_apply] using hc s
  rw [he]
  exact (basisAlgebra raw D).sum_mem fun j _=>(basisAlgebra raw D).mul_mem
    ((basisAlgebra raw D).algebraMap_mem (c j)) (Algebra.subset_adjoin (Set.mem_range_self j))

omit [Fintype I] in
theorem basis_degree (D q : ℕ) {v : S→Base} (hv : v∈basisAlgebra raw D) :
    ∃u∈integralSpace raw (D*(basisSize raw D+2*q-2)),
      ∀s,reduce q (u s)=reduce q (v s) := by
  classical
  have hp : v∈(MvPolynomial.aeval (R:=Base) (generator raw D)).range := by
    simpa only [basisAlgebra,Algebra.adjoin_range_eq_range_aeval] using hv
  obtain ⟨P,hP⟩ := hp
  obtain ⟨L,hL,eL⟩ := integral_degree q P
  choose Q hQ eQ using generator_polynomial raw D
  let u : S→Base := fun s=>eval (fun j=>generator raw D j s) L
  refine ⟨u,?_,?_⟩
  · apply (integral_mem raw _ u).mpr
    refine ⟨eval₂Hom (C.comp rationalMap) Q L,?_,?_⟩
    · exact (substitute_degree rationalMap Q D hQ L).trans
        (by simpa only [mul_comm,Fintype.card_fin] using Nat.mul_le_mul_right D hL)
    · intro s
      simp only [coe_eval₂Hom,eval_eval₂,eQ]
      rw [eval₂_comp]
      congr 1
      apply RingHom.ext
      intro c
      simp
  · intro s
    have ep : eval (fun j=>generator raw D j s) P=v s := by
      have ht := congrFun hP s
      exact (aeval_point (generator raw D) P s).symm.trans ht
    exact (eL (fun j=>generator raw D j s)).trans (congrArg (reduce q) ep)

#print axioms substitute_degree
#print axioms basis_degree

end Paper7.CorrelatedDegree
