import Paper7.GlobalWeightedKnapsack
import Paper7.NormalBarrierAdaptive

/-! One actual all-zero execution of an exact adaptive weighted-bit
algorithm. A node contains the actual integer sum, local probe trees and
requested positions; subsequent nodes may depend on every preceding bit.
-/
namespace Paper7.GlobalWeighted
open scoped BigOperators Classical
open BooleanSection MvPolynomial
open NormalBarrier.Adaptive

variable {I : Type*}

structure Query (I : Type*) where
  atoms : ℕ
  offset : ℤ
  weight : Fin atoms → ℤ
  predicate : Fin atoms → LocalTree I
  allowance : Fin atoms → ℕ
  within : ∀ a, (predicate a).depth ≤ allowance a
  positions : Finset ℕ

def Query.bit (q : Query I) (j : ℕ) (x : I → Bool) : Bool :=
  signedBit j (integerSum Finset.univ q.offset q.weight (fun a => (q.predicate a).run x))

def Query.read (q : Query I) (x : I → Bool) : ℕ → Bool :=
  fun j => if j ∈ q.positions then q.bit j x else false

noncomputable def Query.price (q : Query I) (j : ℕ) : ℕ :=
  knapsack Finset.univ q.weight q.allowance j

noncomputable def Query.polynomial (q : Query I) (j : ℕ) : Poly I :=
  queryPolynomial j Finset.univ q.offset q.weight q.predicate

theorem Query.bit_value (q : Query I) (j : ℕ) (x : I → Bool) :
    value (q.polynomial j) x = bitValue (q.bit j x) := polynomial_value ..

theorem Query.degree (q : Query I) (j : ℕ) :
    (q.polynomial j).totalDegree ≤ q.price j :=
  polynomial_degree j Finset.univ q.offset q.weight q.predicate q.allowance (fun a _ => q.within a)

def zeroTable : I → Bool := fun _ => false

noncomputable def Query.event (q : Query I) : Poly I :=
  ∏ j ∈ q.positions, if q.bit j zeroTable then q.polynomial j else 1-q.polynomial j

theorem Query.event_degree (q : Query I) :
    q.event.totalDegree ≤ ∑ j ∈ q.positions, q.price j := by
  apply (totalDegree_finset_prod _ _).trans
  apply Finset.sum_le_sum
  intro j _
  cases q.bit j zeroTable
  · exact (totalDegree_sub _ _).trans (by simpa using q.degree j)
  · exact q.degree j

theorem Query.event_value (q : Query I) (x : I → Bool) :
    value q.event x = if q.read x = q.read zeroTable then 1 else 0 := by
  unfold event value
  simp only [map_prod]
  have factor (j : ℕ) :
      eval (fun i => bitValue (x i)) (if q.bit j zeroTable then q.polynomial j else 1-q.polynomial j) =
        if q.bit j x = q.bit j zeroTable then 1 else 0 := by
    have ev : eval (fun i => bitValue (x i)) (q.polynomial j) = bitValue (q.bit j x) :=
      q.bit_value j x
    cases hz : q.bit j zeroTable <;> cases hx : q.bit j x <;> simp_all [bitValue]
  simp_rw [factor]
  by_cases h : q.read x = q.read zeroTable
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro j hj
    have e := congrFun h j
    simpa [read, hj] using e
  · rw [if_neg h]
    have bad : ∃ j ∈ q.positions, q.bit j x ≠ q.bit j zeroTable := by
      by_contra! no
      apply h
      funext j
      by_cases hj : j ∈ q.positions <;> simp [read, hj, no]
    obtain ⟨j, hj, ne⟩ := bad
    exact Finset.prod_eq_zero hj (if_neg ne)

noncomputable def pathPolynomial : List (Query I) → Poly I
  | [] => 1
  | q::qs => q.event * pathPolynomial qs

theorem path_degree (qs : List (Query I)) :
    (pathPolynomial qs).totalDegree ≤ (qs.map (fun q => ∑ j ∈ q.positions, q.price j)).sum := by
  induction qs with
  | nil => simp [pathPolynomial]
  | cons q qs ih =>
    exact (totalDegree_mul _ _).trans (Nat.add_le_add q.event_degree ih)

theorem path_value (qs : List (Query I)) (x : I → Bool) :
    value (pathPolynomial qs) x =
      if ∀ q ∈ qs, q.read x = q.read zeroTable then 1 else 0 := by
  induction qs with
  | nil => simp [pathPolynomial, value]
  | cons q qs ih =>
    change value (q.event * pathPolynomial qs) x = _
    rw [show value (q.event * pathPolynomial qs) x = value q.event x * value (pathPolynomial qs) x
      from map_mul (eval _) _ _, q.event_value, ih]
    by_cases hq : q.read x = q.read zeroTable <;>
      by_cases hs : ∀ r ∈ qs, r.read x = r.read zeroTable <;> simp [hq, hs]

variable [Fintype I] [DecidableEq I]

/-- The bit allowance sum is along precisely the actual zero-table path.
No union over executions, geometries or candidate addresses is taken. -/
theorem actual_zero_path (P : Algorithm (Query I) (ℕ → Bool))
    (exactOR : ∀ x, evaluate Query.read x P = false ↔ x = zeroTable) :
    Fintype.card I ≤ ((path Query.read zeroTable P).map
      (fun q => ∑ j ∈ q.positions, q.price j)).sum := by
  let qs := path Query.read zeroTable P
  have indicator : ∀ x, value (pathPolynomial qs) x = if x = zeroTable then 1 else 0 := by
    intro x
    rw [path_value]
    by_cases hx : x = zeroTable
    · subst x
      simp
    · rw [if_neg hx]
      apply if_neg
      intro all
      have sameRun := same Query.read P zeroTable x (fun q hq => (all q hq).symm)
      have z : evaluate Query.read zeroTable P = false := (exactOR _).mpr rfl
      exact hx ((exactOR x).mp (sameRun.symm.trans z))
  exact (zero_indicator_degree (pathPolynomial qs) indicator).trans (path_degree qs)

#print axioms Query.event_value
#print axioms actual_zero_path
end Paper7.GlobalWeighted
