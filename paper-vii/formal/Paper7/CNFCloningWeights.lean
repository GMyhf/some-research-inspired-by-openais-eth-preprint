import Paper7.CNFCloningOccurrences
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The occurrence compiler preserves each assignment's arbitrary weight
when it is attached to the chosen original-variable roots. -/

namespace Paper7.CNFCloning

open DefinitionalCNF
open scoped BigOperators

variable {V : Type} {R : Type*} [Fintype V] [AddCommMonoid R]

noncomputable instance solutionsFintype (F : CNF V) : Fintype {x : V → Bool // Holds F x} :=
  Fintype.ofFinite _

theorem weighted_parsimonious (F : CNF V) (weight : (V → Bool) → R) :
    (∑ y : {y : Clone F → Bool // Holds (encode F) y}, weight (fun v => y.val (root F v)))=
      ∑ x : {x : V → Bool // Holds F x}, weight x.val := by
  exact Equiv.sum_comp (solutionEquiv F) (fun x => weight x.val)

theorem owned_marks [CommSemiring R] (F : CNF V) (U : V × Bool → R) :
    (∑ y : {y : Clone F → Bool // Holds (encode F) y}, ∏ v, U (v,y.val (root F v)))=
      ∑ x : {x : V → Bool // Holds F x}, ∏ v, U (v,x.val v) :=
  weighted_parsimonious F (fun x => ∏ v, U (v,x v))

#print axioms weighted_parsimonious
#print axioms owned_marks

end Paper7.CNFCloning
