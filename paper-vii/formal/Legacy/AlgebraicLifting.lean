import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! Local kernels for AL1 and AL4. In the first theorem the shared
assignment is fixed before the product of the two private sums. -/

namespace AlgebraicLifting

open scoped BigOperators

section Conditioning

variable {R O A B : Type*} [CommSemiring R] [Fintype O] [Fintype A] [Fintype B]

/-- Factor a pair of local weighted moments after identifying the shared pins. -/
theorem conditioned_product (u : O → R) (f : O → A → R) (g : O → B → R) :
    (∑ o, u o * ((∑ a, f o a) * ∑ b, g o b)) =
      ∑ o, ∑ a, ∑ b, u o * (f o a * g o b) := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]

/-- A local observable transition can be applied to already marginalized
private inputs; this includes one-hot transitions of nonlinear finite words. -/
theorem feature_product {K L : Type*} [Fintype K] [Fintype L]
    (u : O → R) (wa : O → A → R) (wb : O → B → R)
    (f : O → A → K → R) (g : O → B → L → R)
    (coef : K → L → R) (out : O → A → B → R)
    (entry : ∀ o a b, out o a b = ∑ k, ∑ l, coef k l * (f o a k * g o b l)) :
    (∑ k, ∑ l, coef k l * ∑ o, u o *
      ((∑ a, wa o a * f o a k) * ∑ b, wb o b * g o b l)) =
      ∑ o, ∑ a, ∑ b, u o * (wa o a * wb o b) * out o a b := by
  classical
  simp_rw [conditioned_product, entry, Finset.mul_sum]
  -- Bring the left sums into the same shared/private/feature order as the right.
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, l]
    rw [Finset.sum_comm]
    enter [2, o]
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
  -- Move l across o,a,b on the left; bring the feature indices into k,l order.
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, o]
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end Conditioning

section Marking

variable {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]

/-- The group scan with independently marked local fibers equals the global
weighted sum over their Cartesian product. Empty groups/fibers are included. -/
theorem marked_group_scan {G : I → Type*} [∀ i, Fintype (G i)]
    (wt localFactor : (i : I) → G i → R) :
    (∏ i, ∑ x, wt i x * localFactor i x) =
      ∑ x : ((i : I) → G i), (∏ i, wt i (x i)) * ∏ i, localFactor i (x i) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.prod_mul_distrib

/-- All scaled hard rays follow from the actual assignment sum over any
commutative semiring without checking a family of numerical scales. -/
theorem scaled_pin (z : I → Bool) (c : (I → Bool) → R) (t : R) :
    (∑ x : I → Bool, c x * ∏ i, (if x i = z i then t else 0)) =
      c z * t ^ Fintype.card I := by
  classical
  rw [Finset.sum_eq_single z]
  · simp
  · intro x _ hne
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
      by_contra! h
      exact hne (funext h)
    have hzero : (∏ j, (if x j = z j then t else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hzero]
  · simp

end Marking

end AlgebraicLifting

#print axioms AlgebraicLifting.conditioned_product
#print axioms AlgebraicLifting.feature_product
#print axioms AlgebraicLifting.marked_group_scan
#print axioms AlgebraicLifting.scaled_pin
