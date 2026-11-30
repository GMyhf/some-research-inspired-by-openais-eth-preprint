import Paper7.FinitePrecisionNativeKernel
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Exact characteristic-zero monomial measurements at the actual retained
indices of an arbitrary sparse tile, including the empty tile. -/

namespace Paper7.NativeExactTile

open FinitePrecision NativeCauchy NativeProbes Polynomial Finset
open scoped BigOperators

variable {K : Type} [Field K] [CharZero K] {k m : ℕ}

/-- The solved coefficients of the genuine Vandermonde interpolation on
the surviving (possibly nonconsecutive) natural indices. -/
noncomputable def coefficient (j : Fin k ↪ ℕ) (v : Fin k→K) (b : Fin k) :=
  (interpolate (fun i => (j i:K)) v).coeff b.val

def measurement (j : Fin k ↪ ℕ) (bits : Fin k→K) (b : Fin k) := ∑h,(j h:K)^b.val*bits h

theorem interpolate_row (j : Fin k ↪ ℕ) (v bits : Fin k→K) :
    ∑h,v h*bits h=∑b,coefficient j v b*measurement j bits b := by
  classical
  have sep : Separated (fun i => (j i:K)) := by
    intro i h hi; apply isUnit_iff_ne_zero.mpr; apply sub_ne_zero.mpr; intro e
    exact hi (j.injective (Nat.cast_injective e))
  have expand (h : Fin k) : v h=∑b:Fin k,coefficient j v b*(j h:K)^b.val := by
    rw [←interpolate_values _ v sep h,eval_eq_sum_range' (n:=k) ((interpolate_degree _ _).trans_lt (by have := h.isLt; omega)),
      ←Fin.sum_univ_eq_sum_range]
    rfl
  calc
    _=∑h,∑b:Fin k,coefficient j v b*(j h:K)^b.val*bits h := by
      apply sum_congr rfl; intro h _; rw [expand,sum_mul]
    _=_ := by rw [sum_comm]; simp only [measurement,mul_sum,mul_assoc]

/-- The printed Cauchy kernel is evaluated at each real column chord
before the monomial Vandermonde system is solved. -/
theorem cauchy_measurements (center : Word m) (chord : Fin k→Word m) (T : K) (j : Fin k ↪ ℕ) (bits : Fin k→K) :
    ∑h,(original center (chord h)).eval₂ (Rat.castHom K) T*bits h=
      ∑b,coefficient j (fun h => (original center (chord h)).eval₂ (Rat.castHom K) T) b*measurement j bits b :=
  interpolate_row j _ bits

#print axioms interpolate_row
#print axioms cauchy_measurements

end Paper7.NativeExactTile
