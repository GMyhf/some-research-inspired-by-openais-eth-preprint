import Paper7.AlgebraEuclideanNetwork
import Mathlib.Algebra.Polynomial.Roots

/-! An honest polynomial coefficient curve specializes into Zariski
closure. Infinitude is stated exactly where it is used. -/

namespace Paper7.BorderCurve

open MvPolynomial EuclideanCuts

variable {I K : Type*} [Field K] [Infinite K]

omit [Infinite K] in
theorem eval_composition (curve : I → Polynomial K) (test : MvPolynomial I K) (t : K) :
    Polynomial.eval t (eval₂Hom Polynomial.C curve test)=eval (fun i => (curve i).eval t) test := by
  induction test using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,eval₂Hom_X',Polynomial.eval_mul,eval_X,hp]

theorem specialize (A : Set (I → K)) (curve : I → Polynomial K)
    (h : ∀ t : K,t≠0 → (fun i => (curve i).eval t)∈A) :
    Border A (fun i => (curve i).eval 0) := by
  intro test ht
  let p : Polynomial K := eval₂Hom Polynomial.C curve test
  have hz : ∀ t : K,t≠0 → p.IsRoot t := by
    intro t hn
    rw [Polynomial.IsRoot,show p=eval₂Hom Polynomial.C curve test from rfl,eval_composition]
    exact ht _ (h t hn)
  have hi : Set.Infinite {t : K | t≠0} := by
    simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using
      (Set.finite_singleton (0:K)).infinite_compl
  have hp : p=0 := p.eq_zero_of_infinite_isRoot (hi.mono (fun t ht => hz t ht))
  rw [← eval_composition,← show p=eval₂Hom Polynomial.C curve test from rfl,hp]
  simp

#print axioms eval_composition
#print axioms specialize

end Paper7.BorderCurve
