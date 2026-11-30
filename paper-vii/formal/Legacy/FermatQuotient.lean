import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Integer identities supporting parallel public-shift implementations of
iterated Fermat quotients. Every division in `delta` is exact on every integer.
This file does not formalize the full layered expressiveness theorem. -/

namespace NativeComplexity

def delta (x : ℤ) : ℤ := (x - x^2) / 2

theorem delta_numerator_even (x : ℤ) : (2 : ℤ) ∣ x - x^2 := by
  have h : (2 : ℤ) ∣ x * (x - 1) :=
    even_iff_two_dvd.mp (Int.even_mul_pred_self x)
  obtain ⟨q, hq⟩ := h
  refine ⟨-q, ?_⟩
  calc
    x - x^2 = -(x * (x - 1)) := by ring
    _ = 2 * (-q) := by rw [hq]; ring

theorem two_mul_delta (x : ℤ) : 2 * delta x = x - x^2 := by
  exact Int.mul_ediv_cancel' (delta_numerator_even x)

def deltaIter (x : ℤ) : ℕ → ℤ
  | 0 => x
  | n + 1 => delta (deltaIter x n)

def shiftWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * shiftWeight n + 1

theorem shiftWeight_add_one (n : ℕ) : shiftWeight n + 1 = 2^n := by
  induction n with
  | zero => simp [shiftWeight]
  | succ n ih =>
    calc
      shiftWeight (n + 1) + 1 = (shiftWeight n + 1) * 2 := by simp [shiftWeight]; omega
      _ = 2^(n + 1) := by rw [ih, pow_succ]

theorem shiftWeight_eq (n : ℕ) : shiftWeight n = 2^n - 1 := by
  have h := shiftWeight_add_one n
  omega

def deltaNumerator (x : ℤ) : ℕ → ℤ
  | 0 => x
  | n + 1 => 2^(shiftWeight n) * deltaNumerator x n - (deltaNumerator x n)^2

theorem deltaNumerator_correct (x : ℤ) (n : ℕ) :
    deltaNumerator x n = (2 : ℤ)^(shiftWeight n) * deltaIter x n := by
  induction n with
  | zero => simp [deltaNumerator, deltaIter, shiftWeight]
  | succ n ih =>
    simp only [deltaNumerator, deltaIter, shiftWeight, ih]
    rw [show (2 : ℤ)^(2 * shiftWeight n + 1) =
      ((2 : ℤ)^(shiftWeight n))^2 * 2 by rw [pow_succ, mul_comm 2 (shiftWeight n), pow_mul]]
    calc
      (2 : ℤ)^(shiftWeight n) * ((2 : ℤ)^(shiftWeight n) * deltaIter x n) -
          ((2 : ℤ)^(shiftWeight n) * deltaIter x n)^2 =
          ((2 : ℤ)^(shiftWeight n))^2 * (deltaIter x n - (deltaIter x n)^2) := by ring
      _ = ((2 : ℤ)^(shiftWeight n))^2 * 2 * delta (deltaIter x n) := by
        rw [← two_mul_delta]; ring

theorem deltaNumerator_divisible (x : ℤ) (n : ℕ) :
    (2 : ℤ)^(shiftWeight n) ∣ deltaNumerator x n := by
  exact ⟨deltaIter x n, deltaNumerator_correct x n⟩

theorem deltaNumerator_division (x : ℤ) (n : ℕ) :
    deltaNumerator x n / (2 : ℤ)^(shiftWeight n) = deltaIter x n := by
  rw [deltaNumerator_correct]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))

theorem delta_affine_chart (r z : ℤ) (u : ℕ) :
    delta (r + 2^(u + 1) * z) =
      delta r + 2^u * ((1 - 2*r)*z - 2^(u + 1)*z^2) := by
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
  rw [two_mul_delta, mul_add, two_mul_delta]
  simp only [pow_succ]
  ring

#print axioms delta_numerator_even
#print axioms two_mul_delta
#print axioms shiftWeight_add_one
#print axioms shiftWeight_eq
#print axioms deltaNumerator_correct
#print axioms deltaNumerator_divisible
#print axioms deltaNumerator_division
#print axioms delta_affine_chart

end NativeComplexity
