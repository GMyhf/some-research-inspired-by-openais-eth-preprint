import Paper7.GadgetTabulation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Boundary-signature substitution with explicit disjoint owners. The
global variable types are indexed families, so every owned pin and every
local witness has exactly one owner. Shared variables occur only in y. -/

namespace Paper7.GadgetOwnership

open scoped BigOperators
open TreeDescent FiniteArithmetic

variable {R : Type} [CommSemiring R]
variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y]
variable {Z W : G → Type} [∀ g, Fintype (Z g)] [∀ g, Fintype (W g)]

theorem owned_substitution (f : ∀ g, Y → Z g → W g → R) :
    (∑ y, ∏ g, ∑ z, ∑ w, f g y z w)=
      ∑ y, ∑ z : ∀ g, Z g, ∑ w : ∀ g, W g, ∏ g, f g y (z g) (w g) := by
  apply Finset.sum_congr rfl
  intro y _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact Fintype.prod_sum (fun g w => f g y (z g) w)

/-- Marks belong to the owner's actual local assignment. They are not
evaluated on a representative assignment from a different component. -/
theorem counted_substitution
    (accept : ∀ g, Y → Z g → W g → Bool) (mark : ∀ g, Z g → R) :
    (∑ y, ∏ g, ∑ z, (∑ w : W g, if accept g y z w then (1:R) else 0)*mark g z)=
      ∑ y, ∑ z : ∀ g, Z g, ∑ w : ∀ g, W g,
        ∏ g, if accept g y (z g) (w g) then mark g (z g) else 0 := by
  simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul]
  exact owned_substitution _

variable {A : G → Type} [∀ g, Fintype (A g)]

noncomputable def contraction (boundary : ∀ g, Y → A g) :
    Circuit R (Σ g, A g) Unit :=
  (finiteSum fun y : Y => finiteProd fun g : G =>
    Expr.atom (.inl ⟨g,boundary g y⟩)).compile

omit [DecidableEq G] [∀ g, Fintype (A g)] in
theorem contraction_correct (boundary : ∀ g, Y → A g)
    (x : (Σ g, A g) → R) :
    evaluate (contraction boundary) x ()=∑ y, ∏ g, x ⟨g,boundary g y⟩ := by
  simp only [contraction,compiled_expr,finiteSum_value,finiteProd_value,exprValue,
    Sum.elim_inl]

omit [DecidableEq G] [∀ g, Fintype (A g)] in
theorem contraction_gates (boundary : ∀ g, Y → A g) :
    (contraction (R:=R) boundary).gates=Fintype.card Y*(Fintype.card G+1) := by
  simp [contraction,finiteSum_ops,finiteProd_ops,Expr.ops,Nat.mul_add]

#print axioms owned_substitution
#print axioms counted_substitution
#print axioms contraction_correct
#print axioms contraction_gates

end Paper7.GadgetOwnership
