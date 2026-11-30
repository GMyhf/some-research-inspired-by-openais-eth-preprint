import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-! Finite scalar and cut-counting ingredients of the Euclidean price bounds.
The tensor-pricing theorem, analytic log-sum estimate, circuit semantics and
native execution model are external to this module. -/

namespace GeometryBudget

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The unit-vector distance tangent follows from its squared-distance identity. -/
theorem distance_tangent (distance inner normSq : K)
    (hsq : distance ^ 2 = 1 - 2 * inner + normSq) :
    distance ≤ 1 - inner + normSq / 2 := by
  nlinarith [sq_nonneg (distance - 1)]

/-- Exact value of the two-supply quadratic at its stationary displacement. -/
theorem displaced_price (W boundary rankCost : K) (hW : W ≠ 0) :
    let t := 2 * (boundary - rankCost) / W
    2 * W - t * boundary + W * t ^ 2 / 4 + t * rankCost =
      2 * W - (boundary - rankCost) ^ 2 / W := by
  dsimp only
  field_simp
  ring

/-- Precise saving from movable suppliers; the zero displacement handles
cuts whose rank wire costs at least their boundary gradient. -/
theorem two_supply_saving (W boundary rankCost price : K) (hW : 0 < W)
    (supply : ∀ t : K, 0 ≤ t →
      price ≤ 2 * W - t * boundary + W * t ^ 2 / 4 + t * rankCost) :
    price ≤ 2 * W - (max (boundary - rankCost) 0) ^ 2 / W := by
  by_cases h : boundary ≤ rankCost
  · have hzero : boundary - rankCost ≤ 0 := sub_nonpos.mpr h
    simpa [max_eq_right hzero] using supply 0 le_rfl
  · have hgap : 0 ≤ boundary - rankCost := sub_nonneg.mpr (le_of_not_ge h)
    have ht : 0 ≤ 2 * (boundary - rankCost) / W :=
      div_nonneg (mul_nonneg (by norm_num) hgap) hW.le
    rw [max_eq_left hgap, ← displaced_price W boundary rankCost hW.ne']
    exact supply _ ht

/-- The uniform rank-cost conclusion with the nonnegative square root
supplied by its two defining properties. -/
theorem rank_cost_from_gap (W eps sumPremium boundary rankCost price root : K)
    (hW : 0 < W) (hroot : 0 ≤ root) (hrootSq : root ^ 2 = W * (eps + sumPremium))
    (target : 2 * W - eps ≤ price)
    (upper : price ≤ 2 * W - (max (boundary - rankCost) 0) ^ 2 / W + sumPremium) :
    boundary - root ≤ rankCost := by
  have hdiv : (max (boundary - rankCost) 0) ^ 2 / W ≤ eps + sumPremium := by
    linarith
  have hsquare : (max (boundary - rankCost) 0) ^ 2 ≤ root ^ 2 := by
    rw [hrootSq, mul_comm W]
    exact (div_le_iff₀ hW).mp hdiv
  have hdelta : max (boundary - rankCost) 0 ≤ root := by
    by_contra! h
    have hsum : 0 < max (boundary - rankCost) 0 + root := by linarith
    nlinarith [mul_pos (sub_pos.mpr h) hsum]
  linarith [le_max_left (boundary - rankCost) 0]

end OrderedField

section CutCount

variable {V : Type*} (Adj : V → V → Prop) (root : V)

private theorem xor_transport {a b c d : Bool}
    (h : (a != b) = (c != d)) : (a != c) = (b != d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Equal cut indicators along a connected relation determine the vertex
coloring once the color of the root is specified. -/
theorem coloring_determined (connected : ∀ v, Relation.ReflTransGen Adj root v)
    (f g : V → Bool) (hr : f root = g root)
    (hedge : ∀ x y, Adj x y → (f x != f y) = (g x != g y)) : f = g := by
  funext v
  have hconstant : (f v != g v) = (f root != g root) := by
    induction connected v with
    | refl => rfl
    | tail _ hxy ih => exact (xor_transport (hedge _ _ hxy)).symm.trans ih
  rw [hr] at hconstant
  simpa using hconstant

/-- Colorings with a prescribed set of cut edges form a fiber. The two
colors of a single root give an injection of this fiber into Bool. -/
def CutFiber (ind : V → V → Bool) :=
  {f : V → Bool // ∀ x y, Adj x y → (f x != f y) = ind x y}

theorem root_bit_injective (connected : ∀ v, Relation.ReflTransGen Adj root v)
    (ind : V → V → Bool) :
    Function.Injective (fun f : CutFiber Adj ind => f.val root) := by
  intro f g h
  apply Subtype.ext
  exact coloring_determined Adj root connected f.val g.val h
    (fun x y hxy => (f.property x y hxy).trans (g.property x y hxy).symm)

/-- In a finite cut fiber, at most two vertex subsets give the prescribed
crossing pattern. Parallel edges can repeat the same endpoint indicator. -/
theorem cut_fiber_card (connected : ∀ v, Relation.ReflTransGen Adj root v)
    (ind : V → V → Bool) [Fintype (CutFiber Adj ind)] :
    Fintype.card (CutFiber Adj ind) ≤ 2 := by
  simpa using Fintype.card_le_of_injective _ (root_bit_injective Adj root connected ind)

end CutCount

#print axioms GeometryBudget.distance_tangent
#print axioms GeometryBudget.displaced_price
#print axioms GeometryBudget.two_supply_saving
#print axioms GeometryBudget.rank_cost_from_gap
#print axioms GeometryBudget.coloring_determined
#print axioms GeometryBudget.root_bit_injective
#print axioms GeometryBudget.cut_fiber_card

end GeometryBudget

