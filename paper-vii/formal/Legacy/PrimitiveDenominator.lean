import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Two exact algebraic steps of A5. The polynomial variable below is a grading
parameter; its coefficient ring can itself be the formal input polynomial ring.
Precision recovery and the cost of the translated inverse remain written proofs.
-/

namespace PrimitiveDenominator

open Polynomial

theorem cross_component {R : Type*} [CommRing R]
    (U V : Polynomial R) (H : R) (d s S : ℕ) (hs : s ≤ S)
    (hjet : ∀ j ≤ d + S, (U - monomial d H * V).coeff j = 0) :
    U.coeff (d + s) = H * V.coeff s := by
  have h := hjet (d + s) (Nat.add_le_add_left hs d)
  have hc : (monomial d H * V).coeff (d + s) = H * V.coeff s := by
    simpa [Nat.add_comm] using Polynomial.coeff_monomial_mul V d s H
  rw [Polynomial.coeff_sub, hc, sub_eq_zero] at h
  exact h

/-- Exact division of a formal variable by the uniformizer cannot have an
integral numerator/denominator pair with a nonzero reduced denominator. -/
theorem scalar_division_denominator_vanishes
    {σ R k : Type*} [CommRing R] [CommRing k] [IsDomain k]
    (φ : R →+* k) (π : R) (hπ : φ π = 0)
    (j : σ) (U V : MvPolynomial σ R)
    (hidentity : MvPolynomial.C π * U = MvPolynomial.X j * V) :
    MvPolynomial.map φ V = 0 := by
  have h := congrArg (MvPolynomial.map φ) hidentity
  have he : (MvPolynomial.X j : MvPolynomial σ k) * MvPolynomial.map φ V = 0 := by
    simpa [hπ] using h.symm
  exact (mul_eq_zero.mp he).resolve_left (MvPolynomial.X_ne_zero j)

end PrimitiveDenominator

#print axioms PrimitiveDenominator.cross_component
#print axioms PrimitiveDenominator.scalar_division_denominator_vanishes
