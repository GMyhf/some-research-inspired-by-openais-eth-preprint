import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Branching on the explicitly declared high-incidence variables

No weights, duplicate branches, or deletion of isolated variables are
hidden in the split: every full assignment has exactly one restriction
to the fixed variables and one restriction to its complement.
-/
namespace SharpETH.Compact
open scoped BigOperators

def joinBits {V : Type} [DecidableEq V] (H : Finset V)
    (h : H → Bool) (g : {v : V // v ∉ H} → Bool) (v : V) : Bool :=
  if hv : v ∈ H then h ⟨v,hv⟩ else g ⟨v,hv⟩

def branchEquiv {V : Type} [DecidableEq V] (H : Finset V) :
    (V → Bool) ≃ ((H → Bool) × ({v : V // v ∉ H} → Bool)) where
  toFun f := (fun v => f v.val, fun v => f v.val)
  invFun hg := joinBits H hg.1 hg.2
  left_inv f := by
    funext v
    by_cases hv : v ∈ H <;> simp [joinBits,hv]
  right_inv hg := by
    apply Prod.ext <;> funext v <;> simp [joinBits,v.property]

theorem branch_count_total {V R : Type} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    (H : Finset V) (f : (V → Bool) → R) :
    (∑ x : V → Bool, f x) =
      ∑ h : H → Bool, ∑ g : {v : V // v ∉ H} → Bool, f (joinBits H h g) := by
  classical
  calc
    _ = ∑ y : (H → Bool) × ({v : V // v ∉ H} → Bool),
        f ((branchEquiv H).symm y) := by
      apply Fintype.sum_equiv (branchEquiv H)
      intro x
      rw [Equiv.symm_apply_apply]
    _ = _ := Fintype.sum_prod_type ..

theorem branch_choices {V : Type} [DecidableEq V] (H : Finset V) :
    Fintype.card (H → Bool) = 2^H.card := by simp

#print axioms branchEquiv
#print axioms branch_count_total
#print axioms branch_choices
end SharpETH.Compact

