import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

namespace NativeGeometry

open Polynomial

variable {R : Type*} [CommRing R]

theorem finite_geometric_identity (r : R) (n : ℕ) :
    (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- Any polynomial with zero constant coefficient has a high-order power. -/
theorem high_power_coeff_zero (r : Polynomial R) (h : r.coeff 0 = 0)
    (n j : ℕ) (hj : j < n) :
    (r ^ n).coeff j = 0 := by
  have hr : (X : Polynomial R) ∣ r := X_dvd_iff.mpr h
  exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hr n) j hj

/-- A factor with n+1 vanishing initial coefficients does not affect the
degree-n coefficient after multiplication by an arbitrary polynomial. -/
theorem truncation_preserves_coeff (h r : Polynomial R)
    (hr : r.coeff 0 = 0) (n : ℕ) :
    (h * (1 - r ^ (n + 1))).coeff n = h.coeff n := by
  have hd : (X : Polynomial R) ^ (n + 1) ∣ h * r ^ (n + 1) := by
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr hr) (n + 1)
  have hz : (h * r ^ (n + 1)).coeff n = 0 :=
    X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)
  rw [mul_sub, mul_one, coeff_sub, hz, sub_zero]

/-- The actual finite geometric inverse, rather than an assumed truncation,
recovers the designated coefficient. -/
theorem geometric_inverse_coeff (h r : Polynomial R)
    (hr : r.coeff 0 = 0) (n : ℕ) :
    ((h * (1 - r)) * (∑ j ∈ Finset.range (n + 1), r ^ j)).coeff n =
      h.coeff n := by
  have heq :
      (h * (1 - r)) * (∑ j ∈ Finset.range (n + 1), r ^ j) =
      h * (1 - r ^ (n + 1)) := by
    rw [mul_assoc, mul_comm (1 - r), finite_geometric_identity]
  rw [heq]
  exact truncation_preserves_coeff h r hr n

end NativeGeometry

#print axioms NativeGeometry.finite_geometric_identity
#print axioms NativeGeometry.high_power_coeff_zero
#print axioms NativeGeometry.truncation_preserves_coeff
#print axioms NativeGeometry.geometric_inverse_coeff
