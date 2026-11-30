import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Integer error transport through a cleared common denominator.
The source-specific pole bounds, public-table invariance, and recursive
precision assignment are paper proofs, not statements of this module. -/

namespace NativeComplexity.Precision

open scoped BigOperators

theorem transport_error_factor (p A b : ℕ) (x y e : ℤ) (hb : b ≤ A)
    (he : x - y = (2 : ℤ)^(p+b) * e) :
    (2 : ℤ)^(A-b) * (x-y) = (2 : ℤ)^(p+A) * e := by
  have hn : (A-b)+(p+b) = p+A := by
    calc
      (A-b)+(p+b) = p+((A-b)+b) := by ac_rfl
      _ = p+A := by rw [Nat.sub_add_cancel hb]
  rw [he, ← mul_assoc, ← pow_add, hn]

theorem transport_error_sum {ι : Type*} (s : Finset ι) (p A : ℕ)
    (b : ι → ℕ) (x y e u : ι → ℤ)
    (hb : ∀ i ∈ s, b i ≤ A)
    (he : ∀ i ∈ s, x i-y i = (2 : ℤ)^(p+b i)*e i) :
    ∑ i ∈ s, u i * ((2 : ℤ)^(A-b i)*(x i-y i)) =
      (2 : ℤ)^(p+A) * ∑ i ∈ s, u i*e i := by
  calc
    _ = ∑ i ∈ s, (2 : ℤ)^(p+A)*(u i*e i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [transport_error_factor p A (b i) (x i) (y i) (e i) (hb i hi) (he i hi)]
      ring
    _ = _ := by rw [Finset.mul_sum]

theorem common_divisibility (p A : ℕ) (x y e : ℤ)
    (he : x-y = (2 : ℤ)^(p+A)*e) (hy : (2 : ℤ)^A ∣ y) :
    (2 : ℤ)^A ∣ x := by
  rcases hy with ⟨z, hz⟩
  refine ⟨z+(2 : ℤ)^p*e, ?_⟩
  calc
    x = y+(2 : ℤ)^(p+A)*e := by rw [← he]; ring
    _ = (2 : ℤ)^A*(z+(2 : ℤ)^p*e) := by rw [hz, pow_add]; ring

theorem exact_division_error (p A : ℕ) (x y e : ℤ)
    (he : x-y = (2 : ℤ)^(p+A)*e) (hy : (2 : ℤ)^A ∣ y) :
    x / (2 : ℤ)^A - y / (2 : ℤ)^A = (2 : ℤ)^p*e := by
  rcases hy with ⟨z, hz⟩
  have hx : x = (2 : ℤ)^A*(z+(2 : ℤ)^p*e) := by
    calc
      x = y+(2 : ℤ)^(p+A)*e := by rw [← he]; ring
      _ = (2 : ℤ)^A*(z+(2 : ℤ)^p*e) := by rw [hz, pow_add]; ring
  have hA : (2 : ℤ)^A ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hx, hz, Int.mul_ediv_cancel_left _ hA, Int.mul_ediv_cancel_left _ hA]
  ring

#print axioms transport_error_factor
#print axioms transport_error_sum
#print axioms common_divisibility
#print axioms exact_division_error

end NativeComplexity.Precision
