import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# A division-free inverse for a nilpotent perturbation of the identity

This module proves the constructive inverse used in the whole-cell division
hierarchy. It does not formalize the Newton-binomial chart construction,
the source interpolation algorithm, or a running-time lower bound.
-/

namespace NativeComplexity

variable {R : Type*} [CommRing R]

def inverseIter (h : R → R) (y : R) : ℕ → R
  | 0 => 0
  | n + 1 => y - 2 * h (inverseIter h y n)

def DivisibilityPreserving (h : R → R) : Prop :=
  ∀ a b, a - b ∣ h a - h b

theorem polynomial_divisibilityPreserving (p : Polynomial R) :
    DivisibilityPreserving p.eval := by
  intro a b
  exact Polynomial.sub_dvd_eval_sub a b p

theorem inverseIter_error (h : R → R) (hh : DivisibilityPreserving h)
    (x : R) (n : ℕ) :
    ∃ q : R, inverseIter h (x + 2 * h x) n - x = (2 : R)^n * q := by
  induction n with
  | zero =>
    exact ⟨-x, by simp [inverseIter]⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨t, ht⟩ := hh (inverseIter h (x + 2 * h x) n) x
    refine ⟨-q * t, ?_⟩
    simp only [inverseIter, pow_succ]
    calc
      x + 2 * h x - 2 * h (inverseIter h (x + 2 * h x) n) - x =
          -2 * (h (inverseIter h (x + 2 * h x) n) - h x) := by ring
      _ = -2 * ((inverseIter h (x + 2 * h x) n - x) * t) := by rw [ht]
      _ = (2 : R)^n * 2 * (-q * t) := by rw [hq]; ring

theorem inverseIter_residual (h : R → R) (hh : DivisibilityPreserving h)
    (y : R) (n : ℕ) :
    ∃ q : R, inverseIter h y n + 2 * h (inverseIter h y n) - y =
      (2 : R)^n * q := by
  induction n with
  | zero =>
    exact ⟨2 * h 0 - y, by simp [inverseIter]⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨t, ht⟩ := hh (inverseIter h y (n + 1)) (inverseIter h y n)
    refine ⟨-q * t, ?_⟩
    have hd : inverseIter h y (n + 1) - inverseIter h y n = -(2 : R)^n * q := by
      simp only [inverseIter]
      calc
        y - 2 * h (inverseIter h y n) - inverseIter h y n =
          -(inverseIter h y n + 2 * h (inverseIter h y n) - y) := by ring
        _ = -(2 : R)^n * q := by rw [hq]; ring
    calc
      inverseIter h y (n + 1) + 2 * h (inverseIter h y (n + 1)) - y =
          2 * (h (inverseIter h y (n + 1)) - h (inverseIter h y n)) := by
            rw [inverseIter]; ring
      _ = 2 * ((inverseIter h y (n + 1) - inverseIter h y n) * t) := by rw [ht]
      _ = (2 : R)^(n + 1) * (-q * t) := by rw [hd, pow_succ]; ring

theorem inverseIter_leftInverse (h : R → R) (hh : DivisibilityPreserving h)
    (p : ℕ) (hp : (2 : R)^p = 0) :
    Function.LeftInverse (fun y => inverseIter h y p) (fun x => x + 2 * h x) := by
  intro x
  obtain ⟨q, hq⟩ := inverseIter_error h hh x p
  apply sub_eq_zero.mp
  simpa [hp] using hq

theorem inverseIter_rightInverse (h : R → R) (hh : DivisibilityPreserving h)
    (p : ℕ) (hp : (2 : R)^p = 0) :
    Function.RightInverse (fun y => inverseIter h y p) (fun x => x + 2 * h x) := by
  intro y
  obtain ⟨q, hq⟩ := inverseIter_residual h hh y p
  apply sub_eq_zero.mp
  simpa [hp] using hq

theorem perturbation_bijective (h : R → R) (hh : DivisibilityPreserving h)
    (p : ℕ) (hp : (2 : R)^p = 0) :
    Function.Bijective (fun x => x + 2 * h x) := by
  exact ⟨(inverseIter_leftInverse h hh p hp).injective,
    (inverseIter_rightInverse h hh p hp).surjective⟩

theorem zmod_two_pow (p : ℕ) : (2 : ZMod (2^p))^p = 0 := by
  have h := ZMod.natCast_self (2^p)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem polynomial_perturbation_bijective (p : ℕ) (h : Polynomial (ZMod (2^p))) :
    Function.Bijective (fun x => x + 2 * h.eval x) := by
  exact perturbation_bijective h.eval (polynomial_divisibilityPreserving h) p
    (zmod_two_pow p)

#print axioms polynomial_divisibilityPreserving
#print axioms inverseIter_error
#print axioms inverseIter_residual
#print axioms inverseIter_leftInverse
#print axioms inverseIter_rightInverse
#print axioms perturbation_bijective
#print axioms zmod_two_pow
#print axioms polynomial_perturbation_bijective

end NativeComplexity
