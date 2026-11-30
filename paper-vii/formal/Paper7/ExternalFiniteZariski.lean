import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! A finite family of coefficient loci has the usual finite-union closure
law, directly in terms of actual polynomial tests over the original field. -/

noncomputable section

namespace Paper7.BalancedFactors.Profiles

open MvPolynomial Finset
open scoped BigOperators Classical

theorem finite_polynomial_alternative {G K J : Type*} [Field K] [Fintype J]
    (A : J → Set (G → K)) (S : Set (G → K)) (target : G → K)
    (covered : ∀ z ∈ S, ∃ j, z ∈ A j)
    (limit : ∀ p : MvPolynomial G K, (∀ z ∈ S, eval z p = 0) → eval target p = 0) :
    ∃ j, ∀ p : MvPolynomial G K, (∀ z ∈ A j, eval z p = 0) → eval target p = 0 := by
  by_contra missing
  push Not at missing
  choose f vanishes separates using missing
  have zero := limit (∏ j, f j) (by
    intro z hz
    obtain ⟨j,hj⟩ := covered z hz
    rw [map_prod]
    exact prod_eq_zero (mem_univ j) (vanishes j z hj))
  rw [map_prod] at zero
  exact (prod_ne_zero_iff.mpr fun j _ => separates j) zero

#print axioms finite_polynomial_alternative

end Paper7.BalancedFactors.Profiles
