import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The integer recovery identities used in D2 and D6a.
The finite code supplied here can already combine all vertex exponents for
one edge assignment. The results do not assume an implementation of the
Appendix D recursion or make a claim about its time complexity. -/

namespace NativeComplexity.IntegerWeightCode

open scoped BigOperators

def histogram {ι : Type*} {d : ℕ} (s : Finset ι)
    (code : ι → Option (Fin d)) (j : Fin d) : ℕ :=
  ∑ x ∈ s, if code x = some j then 1 else 0

theorem histogram_le_card {ι : Type*} {d : ℕ} (s : Finset ι)
    (code : ι → Option (Fin d)) (j : Fin d) :
    histogram s code j ≤ s.card := by
  calc
    _ ≤ ∑ _x ∈ s, 1 := Finset.sum_le_sum (fun x _ => by
      split <;> omega)
    _ = _ := by simp

theorem histogram_lt_precision {ι : Type*} {d m : ℕ} (s : Finset ι)
    (code : ι → Option (Fin d)) (j : Fin d) (cap : s.card ≤ 2 ^ m) :
    histogram s code j < 2 ^ (m + 1) := by
  have upper := (histogram_le_card s code j).trans cap
  have positive := Nat.two_pow_pos m
  rw [pow_succ]
  omega

theorem histogram_eval {ι R : Type*} [CommSemiring R] {d : ℕ}
    (s : Finset ι) (code : ι → Option (Fin d)) (g : R) :
    (∑ j : Fin d, (histogram s code j : R) * g ^ (j : ℕ)) =
      ∑ x ∈ s, (code x).elim 0 (fun j => g ^ (j : ℕ)) := by
  classical
  simp only [histogram, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  cases hc : code x with
  | none => simp
  | some j => simp [ite_mul]

def evalDigits (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + base * evalDigits base xs

def Balanced (base digit : ℤ) : Prop :=
  -base < 2 * digit ∧ 2 * digit < base

theorem signed_step {base x y q r : ℤ} (hb : 0 < base)
    (hx : Balanced base x) (hy : Balanced base y)
    (he : x + base * q = y + base * r) : x = y ∧ q = r := by
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  rcases lt_trichotomy q r with lt | eq | gt
  · have gap : 0 ≤ r - q - 1 := by omega
    nlinarith [mul_nonneg (le_of_lt hb) gap]
  · subst r
    exact ⟨by linarith, rfl⟩
  · have gap : 0 ≤ q - r - 1 := by omega
    nlinarith [mul_nonneg (le_of_lt hb) gap]

theorem signed_code_unique (base : ℤ) (positive : 0 < base)
    (xs ys : List ℤ) (length_eq : xs.length = ys.length)
    (bounded_x : ∀ x ∈ xs, Balanced base x)
    (bounded_y : ∀ y ∈ ys, Balanced base y)
    (encoded : evalDigits base xs = evalDigits base ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at length_eq
    | cons y ys =>
      obtain ⟨heads, tails⟩ := signed_step positive
        (bounded_x x (by simp)) (bounded_y y (by simp)) encoded
      have eq_tail := ih ys (by simpa using length_eq)
        (fun a ha => bounded_x a (List.mem_cons_of_mem x ha))
        (fun a ha => bounded_y a (List.mem_cons_of_mem y ha)) tails
      simp [heads, eq_tail]

#print axioms histogram_le_card
#print axioms histogram_lt_precision
#print axioms histogram_eval
#print axioms signed_step
#print axioms signed_code_unique

end NativeComplexity.IntegerWeightCode
