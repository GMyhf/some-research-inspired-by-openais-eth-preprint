import Paper7.MainHermite
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Rational origin weights work on every commutative rational algebra,
including rings with nilpotents and multivariate marker coefficient rings. -/

namespace Paper7.MainHermite

open Polynomial
open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [CommRing A] [Algebra ℚ A]

noncomputable def scanRow (t : I→ℚ) (ht : Function.Injective t) (J : ℕ) : A[X] →ₗ[A] A :=
  ∑ i, ∑ j : Fin J, algebraMap ℚ A (weight t ht J i j) •
    ((lcoeff A j.val).comp (taylor (algebraMap ℚ A (t i))))

theorem scanRow_apply (t : I→ℚ) (ht : Function.Injective t) (J : ℕ) (p : A[X]) :
    scanRow t ht J p=∑ i, ∑ j : Fin J, algebraMap ℚ A (weight t ht J i j)*
      (taylor (algebraMap ℚ A (t i)) p).coeff j.val := by
  simp only [scanRow,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,lcoeff_apply,smul_eq_mul]

theorem map_taylor_coeff {R S : Type} [CommRing R] [CommRing S] (f : R→+*S)
    (t : R) (p : R[X]) (j : ℕ) :
    f ((taylor t p).coeff j) = (taylor (f t) (p.map f)).coeff j := by
  rw [← coeff_map]
  simp [taylor_apply,map_comp]

theorem basis_scan (t : I→ℚ) (ht : Function.Injective t) (J : ℕ) (s : ℕ) (hs : s<Fintype.card I*J) :
    scanRow t ht J ((X:A[X])^s) = ((X:A[X])^s).coeff 0 := by
  have h := congrArg (algebraMap ℚ A) (rational_origin t ht J ((X:ℚ[X])^s) (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hs))
  simp only [map_sum,map_mul,map_taylor_coeff,Polynomial.map_pow,map_X] at h
  rw [← coeff_map,Polynomial.map_pow,map_X] at h
  simpa only [scanRow_apply] using h.symm

omit [Algebra ℚ A] in
theorem linear_support (L : A[X]→ₗ[A]A) (p : A[X]) :
    L p=∑ s∈p.support, p.coeff s*L ((X:A[X])^s) := by
  calc
    _ = L (∑ s∈p.support, C (p.coeff s)*X^s) := congrArg L p.as_sum_support_C_mul_X_pow
    _ = _ := by simp only [map_sum,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

theorem algebra_origin (t : I→ℚ) (ht : Function.Injective t) (J : ℕ) (p : A[X])
    (hd : p.degree<↑(Fintype.card I*J)) :
    p.eval 0=∑ i, ∑ j : Fin J, algebraMap ℚ A (weight t ht J i j)*
      (taylor (algebraMap ℚ A (t i)) p).coeff j.val := by
  rw [← scanRow_apply,← coeff_zero_eq_eval_zero]
  change (lcoeff A 0) p=scanRow t ht J p
  rw [linear_support (lcoeff A 0),linear_support (scanRow t ht J)]
  apply Finset.sum_congr rfl
  intro s hs
  have lt := (le_degree_of_mem_supp s hs).trans_lt hd
  rw [basis_scan t ht J s (WithBot.coe_lt_coe.mp lt)]
  rfl

end Paper7.MainHermite

#print axioms Paper7.MainHermite.map_taylor_coeff
#print axioms Paper7.MainHermite.basis_scan
#print axioms Paper7.MainHermite.algebra_origin
