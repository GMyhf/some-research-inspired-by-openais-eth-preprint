import Paper7.GlobalWeightedAdaptive

/-! The two literal upper-bound query gadgets in GB5. A group is evaluated
by an actual bounded-depth OR tree, and only the stated signed low bits
are returned. The high bit is never replaced by a free global OR oracle.
-/
namespace Paper7.GlobalWeighted
open scoped BigOperators Classical
open NormalBarrier.Adaptive

namespace LocalTree
variable {I : Type*}

def options : List (Option I) → LocalTree I
  | [] => .leaf false
  | none::xs => options xs
  | some i::xs => .ask i (options xs) (.leaf true)

theorem options_depth (xs : List (Option I)) : (options xs).depth ≤ xs.length := by
  induction xs with
  | nil => simp [options, depth]
  | cons a xs ih =>
    cases a <;> simp only [options, depth, Nat.max_zero, List.length_cons] <;> omega

theorem options_run (xs : List (Option I)) (x : I → Bool) :
    (options xs).run x = true ↔ ∃ i, some i ∈ xs ∧ x i = true := by
  induction xs with
  | nil => simp [options, run]
  | cons a xs ih =>
    cases a with
    | none => simpa [options] using ih
    | some i =>
      cases h : x i <;> simp [options, run, h, ih]
end LocalTree

def population {L : ℕ} (b : Fin L → Bool) : ℕ := ∑ a, if b a then 1 else 0

theorem population_le {L : ℕ} (b : Fin L → Bool) : population b ≤ L := by
  calc
    population b ≤ ∑ _a : Fin L, 1 := Finset.sum_le_sum (fun a _ => by split <;> omega)
    _ = L := by simp

theorem population_zero {L : ℕ} (b : Fin L → Bool) :
    population b = 0 ↔ ∀ a, b a = false := by
  simp [population]

theorem population_pos {L : ℕ} (b : Fin L → Bool) :
    0 < population b ↔ ∃ a, b a = true := by
  rw [Nat.pos_iff_ne_zero, ne_eq, population_zero]
  simp

theorem unit_weight_sum {L : ℕ} (c : ℤ) (b : Fin L → Bool) :
    integerSum Finset.univ c (fun _ => 1) b = c + (population b : ℤ) := by
  simp [integerSum, population]

theorem biased_bit (j k : ℕ) (hk : k ≤ 2^j) :
    (2^j-1+k).testBit j = decide (0 < k) := by
  have hp : 0 < 2^j := pow_pos (by decide) _
  by_cases h : k = 0
  · subst k
    simp
  · have split : 2^j-1+k = 2^j+(k-1) := by omega
    rw [split, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (by omega : k-1 < 2^j)]
    simp [show 0 < k by omega]

theorem word_bits (w k : ℕ) (hk : k < 2^w) :
    (∃ j ∈ Finset.range w, k.testBit j = true) ↔ 0 < k := by
  constructor
  · rintro ⟨j, _, hj⟩
    by_contra! h
    have z : k = 0 := by omega
    simp [z] at hj
  · intro h
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_gt h)
    refine ⟨j, Finset.mem_range.mpr ?_, hj⟩
    by_contra! le
    have tooBig := Nat.ge_two_pow_of_testBit hj
    have powle := Nat.pow_le_pow_right (by decide : 0 < 2) le
    omega

def singleQuery {I : Type*} (j t : ℕ) (T : Fin (2^j) → LocalTree I)
    (ht : ∀ a, (T a).depth ≤ t) : Query I where
  atoms := 2^j
  offset := ((2^j-1 : ℕ) : ℤ)
  weight := fun _ => 1
  predicate := T
  allowance := fun _ => t
  within := ht
  positions := {j}

theorem single_answer {I : Type*} (j t : ℕ) (T : Fin (2^j) → LocalTree I)
    (ht : ∀ a, (T a).depth ≤ t) (x : I → Bool) :
    (singleQuery j t T ht).read x j = true ↔ ∃ a, (T a).run x = true := by
  simp only [Query.read, singleQuery, Finset.mem_singleton, if_true, Query.bit]
  rw [unit_weight_sum, ← Nat.cast_add, signedBit_natural, biased_bit _ _ (population_le _),
    decide_eq_true_eq, population_pos]

def wordQuery {I : Type*} (w t : ℕ) (T : Fin (2^w-1) → LocalTree I)
    (ht : ∀ a, (T a).depth ≤ t) : Query I where
  atoms := 2^w-1
  offset := 0
  weight := fun _ => 1
  predicate := T
  allowance := fun _ => t
  within := ht
  positions := Finset.range w

theorem word_answer {I : Type*} (w t : ℕ) (T : Fin (2^w-1) → LocalTree I)
    (ht : ∀ a, (T a).depth ≤ t) (x : I → Bool) :
    (∃ j ∈ Finset.range w, (wordQuery w t T ht).read x j = true) ↔ ∃ a, (T a).run x = true := by
  have small : population (fun a => (T a).run x) < 2^w := by
    have h := population_le (fun a => (T a).run x)
    have hp : 0 < 2^w := pow_pos (by decide) _
    omega
  have one (j : ℕ) (hj : j ∈ Finset.range w) :
      (wordQuery w t T ht).read x j = (population (fun a => (T a).run x)).testBit j := by
    simp only [Query.read, wordQuery, hj, if_true, Query.bit]
    rw [unit_weight_sum, zero_add, signedBit_natural]
  have eq : (∃ j ∈ Finset.range w, (wordQuery w t T ht).read x j = true) ↔
      ∃ j ∈ Finset.range w, (population (fun a => (T a).run x)).testBit j = true := by
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [one j hj]
  exact eq.trans ((word_bits w _ small).trans (population_pos _))

#print axioms single_answer
#print axioms word_answer
end Paper7.GlobalWeighted
