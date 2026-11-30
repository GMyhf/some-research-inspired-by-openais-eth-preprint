import Paper7.GlobalWeightedCover

/-! Exact lower bounds on the number of actual calls, obtained from the
same zero-input path and the original per-answer valuation prices. -/
namespace Paper7.GlobalWeighted
open scoped BigOperators Classical
open NormalBarrier.Adaptive

variable {I : Type*}

def SingleLegal (j t : ℕ) (q : Query I) : Prop :=
  q.positions = {j} ∧ ∀ a, q.allowance a ≤ t

def WordLegal (w t : ℕ) (q : Query I) : Prop :=
  q.positions = Finset.range w ∧ ∀ a, q.allowance a ≤ t

theorem geometric (w : ℕ) : (∑ j ∈ Finset.range w, 2^j) = 2^w-1 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h : 0 < 2^w := pow_pos (by decide) _
    omega

theorem single_price (q : Query I) (j t : ℕ) (h : SingleLegal j t q) :
    (∑ k ∈ q.positions, q.price k) ≤ t*2^j := by
  rw [h.1, Finset.sum_singleton]
  exact knapsack_uniform _ _ _ _ _ (fun a _ => h.2 a)

theorem word_price (q : Query I) (w t : ℕ) (h : WordLegal w t q) :
    (∑ k ∈ q.positions, q.price k) ≤ t*(2^w-1) := by
  rw [h.1]
  calc
    (∑ k ∈ Finset.range w, q.price k) ≤ ∑ k ∈ Finset.range w, t*2^k :=
      Finset.sum_le_sum (fun k _ => knapsack_uniform _ _ _ _ _ (fun a _ => h.2 a))
    _ = t*(2^w-1) := by rw [← Finset.mul_sum, geometric]

theorem list_price (qs : List (Query I)) (B : ℕ)
    (h : ∀ q ∈ qs, (∑ j ∈ q.positions, q.price j) ≤ B) :
    (qs.map (fun q => ∑ j ∈ q.positions, q.price j)).sum ≤ qs.length*B := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have a := h q (by simp)
    have b := ih (fun r hr => h r (by simp [hr]))
    omega

variable [Fintype I] [DecidableEq I]

theorem single_lower (P : Algorithm (Query I) (ℕ → Bool)) (j t : ℕ) (ht : 0 < t)
    (correct : ∀ x, evaluate Query.read x P = false ↔ x = zeroTable)
    (legal : ∀ q ∈ path Query.read zeroTable P, SingleLegal j t q) :
    ceiling (Fintype.card I) (t*2^j) ≤ (path Query.read zeroTable P).length := by
  apply ceiling_minimal _ _ _ (Nat.mul_pos ht (pow_pos (by decide) _))
  exact (actual_zero_path P correct).trans
    (list_price _ _ (fun q hq => single_price q j t (legal q hq)))

theorem word_lower (P : Algorithm (Query I) (ℕ → Bool)) (w t : ℕ) (hw : 0 < w) (ht : 0 < t)
    (correct : ∀ x, evaluate Query.read x P = false ↔ x = zeroTable)
    (legal : ∀ q ∈ path Query.read zeroTable P, WordLegal w t q) :
    ceiling (Fintype.card I) (t*(2^w-1)) ≤ (path Query.read zeroTable P).length := by
  have hp : 0 < 2^w-1 := by have := Nat.one_lt_two_pow (by omega : w ≠ 0); omega
  apply ceiling_minimal _ _ _ (Nat.mul_pos ht hp)
  exact (actual_zero_path P correct).trans
    (list_price _ _ (fun q hq => word_price q w t (legal q hq)))

#print axioms single_lower
#print axioms word_lower
end Paper7.GlobalWeighted
