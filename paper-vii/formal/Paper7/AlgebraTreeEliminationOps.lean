import Paper7.AlgebraTreeLattice
import Mathlib.Tactic.Linarith

/-! Exact arithmetic and valuation-comparison accounting for the explicit column
algorithm in A2. A tabulated family is assembled once and subsequently indexed. -/

namespace Paper7.TreeDescent.Elimination

open scoped BigOperators

structure Computation (α : Type*) where
  value : α
  steps : ℕ

namespace Computation

def pure (x : α) : Computation α := ⟨x, 0⟩
def primitive (x : α) : Computation α := ⟨x, 1⟩
def bind (x : Computation α) (f : α → Computation β) : Computation β :=
  let y := f x.value
  ⟨y.value, x.steps + y.steps⟩
def map (f : α → β) (x : Computation α) : Computation β := ⟨f x.value, x.steps⟩
def table {n : ℕ} (f : Fin n → Computation α) : Computation (Fin n → α) :=
  ⟨fun i => (f i).value, ∑ i, (f i).steps⟩

end Computation

open Computation

variable (O K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

noncomputable def lesser (x y : K) : Computation Bool :=
  primitive (decide (ValuationRing.valuation O K x ≤ ValuationRing.valuation O K y))

/-- Compare a candidate against the previously selected pivot once. -/
noncomputable def pivot : (m : ℕ) → (Fin (m+1) → K) → Computation (Fin (m+1))
  | 0, _ => pure 0
  | m+1, x => (pivot m (fun i => x i.succ)).bind fun p =>
      (lesser O K (x p.succ) (x 0)).map (fun take => if take then 0 else p.succ)

theorem pivot_cost (m : ℕ) (x : Fin (m+1) → K) : (pivot O K m x).steps = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (pivot O K m (fun i => x i.succ)).steps + 1 = m + 1
    rw [ih]

theorem pivot_max (m : ℕ) (x : Fin (m+1) → K) (i : Fin (m+1)) :
    ValuationRing.valuation O K (x i) ≤ ValuationRing.valuation O K (x (pivot O K m x).value) := by
  induction m with
  | zero => have h : i = 0 := Fin.ext (by omega); rw [h]; exact le_rfl
  | succ m ih =>
    let p := (pivot O K m (fun i => x i.succ)).value
    by_cases h : ValuationRing.valuation O K (x p.succ) ≤ ValuationRing.valuation O K (x 0)
    · have hp : (pivot O K (m+1) x).value = 0 := by
        change (if decide (ValuationRing.valuation O K (x p.succ) ≤ ValuationRing.valuation O K (x 0)) then 0 else p.succ) = _
        simp [h]
      rw [hp]
      cases i using Fin.cases with
      | zero => exact le_rfl
      | succ j => exact (ih (fun i => x i.succ) j).trans h
    · have hp : (pivot O K (m+1) x).value = p.succ := by
        change (if decide (ValuationRing.valuation O K (x p.succ) ≤ ValuationRing.valuation O K (x 0)) then 0 else p.succ) = _
        simp [h]
      rw [hp]
      cases i using Fin.cases with
      | zero => exact le_of_not_ge h
      | succ j => exact ih (fun i => x i.succ) j

/-- Pivots need only dominate the current first coordinate in the multiplicative valuation. -/
theorem pivot_ratio (x y : K) (hy : y ≠ 0)
    (h : ValuationRing.valuation O K x ≤ ValuationRing.valuation O K y) :
    ∃ a : O, algebraMap O K a = x / y := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,(eq_div_iff hy).mpr (by simpa [Algebra.smul_def] using ha)⟩

end Paper7.TreeDescent.Elimination

#print axioms Paper7.TreeDescent.Elimination.pivot_max
#print axioms Paper7.TreeDescent.Elimination.pivot_cost
#print axioms Paper7.TreeDescent.Elimination.pivot_ratio
