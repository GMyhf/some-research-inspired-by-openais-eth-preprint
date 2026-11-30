import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

namespace ModelEquivalence

open Polynomial

/-- The independent threshold witnesses over each accepted assignment have
exactly the desired multiplicity.  The Boolean gate encoding is separate. -/
theorem witness_count {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (weight : A → I → ℕ) :
    Fintype.card (Σ a : A, (i : I) → Fin (weight a i)) =
      ∑ a : A, ∏ i : I, weight a i := by
  classical
  simp [Fintype.card_sigma, Fintype.card_pi]

section SoftPins

variable {R E : Type*} [CommSemiring R] [DecidableEq E]

/-- A selected edge supplies its weight times the common scale; every
unselected edge supplies a polynomial in that scale having value one at zero. -/
noncomputable def softTerm (edges selected : Finset E) (weight : E → R)
    (absent : E → Polynomial R) : Polynomial R :=
  (∏ e ∈ selected, X * C (weight e)) * ∏ e ∈ edges \ selected, absent e

theorem softTerm_coeff_card (edges selected : Finset E) (weight : E → R)
    (absent : E → Polynomial R) (hzero : ∀ e, (absent e).eval 0 = 1) :
    (softTerm edges selected weight absent).coeff selected.card =
      ∏ e ∈ selected, weight e := by
  classical
  unfold softTerm
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc,
    coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
  simp [Polynomial.eval_prod, hzero]

/-- This is the degree slice for every equal-cardinality family of edge sets.
Take R to be a polynomial ring in free edge weights and the sets to be the
Hamiltonian cycles to obtain the slice identity in M3. -/
theorem soft_family_component (edges : Finset E) (family : Finset (Finset E))
    (size : ℕ) (hsize : ∀ c ∈ family, c.card = size) (weight : E → R)
    (absent : E → Polynomial R) (hzero : ∀ e, (absent e).eval 0 = 1) :
    (∑ c ∈ family, softTerm edges c weight absent).coeff size =
      ∑ c ∈ family, ∏ e ∈ c, weight e := by
  classical
  rw [finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro c hc
  rw [← hsize c hc, softTerm_coeff_card edges c weight absent hzero]

end SoftPins

end ModelEquivalence

#print axioms ModelEquivalence.witness_count
#print axioms ModelEquivalence.softTerm_coeff_card
#print axioms ModelEquivalence.soft_family_component
