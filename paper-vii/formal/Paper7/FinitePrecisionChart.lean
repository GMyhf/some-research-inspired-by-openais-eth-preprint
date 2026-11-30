import FermatQuotient
import HenselInverse
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Iterated Fermat quotients give an integral coordinate chart with odd
linear part, on every binary residue class. Its finite inverse is a genuine
integer polynomial, constructed by the nilpotent iteration. -/

namespace Paper7.FinitePrecision

open NativeComplexity Polynomial

private theorem deltaIter_first (x : ℤ) (s : ℕ) :
    deltaIter x (s+1) = deltaIter (delta x) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [deltaIter, ih, deltaIter]

private noncomputable def chartCorrection (r : ℤ) (s : ℕ) : Polynomial ℤ :=
  -C r * X - (2 : Polynomial ℤ)^s * X^2

noncomputable def chartTail (r : ℤ) : ℕ → Polynomial ℤ
  | 0 => 0
  | s+1 => chartCorrection r s +
      (chartTail (delta r) s).comp (X + 2 * chartCorrection r s)

/-- The formula holds over the integers before reducing to any word width. -/
theorem iterated_fermat_chart (r z : ℤ) (s : ℕ) :
    deltaIter (r + 2^s*z) s = deltaIter r s + z + 2 * (chartTail r s).eval z := by
  induction s generalizing r z with
  | zero => simp [chartTail, deltaIter]
  | succ s ih =>
    rw [deltaIter_first, deltaIter_first r, delta_affine_chart]
    rw [ih]
    simp only [chartTail, eval_add, eval_comp, eval_ofNat, eval_mul, eval_X]
    simp only [chartCorrection, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, eval_ofNat]
    have he : (1-2*r)*z-2^(s+1)*z^2 = z+2*(-r*z-2^s*z^2) := by rw [pow_succ]; ring
    rw [he]
    ring

/-- Agreed low s digits plus one parity in the Fermat coordinate are
equivalent to agreement of the original words through digit s. -/
theorem fermat_next_digit_iff (x r : ℤ) (s : ℕ) :
    x ≡ r [ZMOD (2 : ℤ)^(s+1)] ↔
    x ≡ r [ZMOD (2 : ℤ)^s] ∧ deltaIter x s ≡ deltaIter r s [ZMOD 2] := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp h.symm
    refine ⟨h.of_dvd (pow_dvd_pow 2 (by omega)), ?_⟩
    rw [show x = r + 2^s*(2*u) by rw [hu,pow_succ]; ring, iterated_fermat_chart]
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-u-(chartTail r s).eval (2*u), by ring⟩
  · rintro ⟨hs,hp⟩
    obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp hs.symm
    rw [hu, iterated_fermat_chart] at hp
    obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp hp.symm
    apply Int.ModEq.symm
    apply Int.modEq_iff_add_fac.mpr
    refine ⟨v-(chartTail r s).eval u, ?_⟩
    have hh : u = 2*(v-(chartTail r s).eval u) := by linarith
    rw [hu, pow_succ]
    rw [mul_assoc, ← hh]

/-- Explicit integral inverse polynomial for a fixed chart at a finite width. -/
noncomputable def inverseChart (r : ℤ) (s : ℕ) : ℕ → Polynomial ℤ
  | 0 => 0
  | p+1 => X - C (deltaIter r s) - 2 * (chartTail r s).comp (inverseChart r s p)

private theorem eval_inverseChart (r : ℤ) (s p : ℕ) (y : ℤ) :
    (inverseChart r s p).eval y =
      inverseIter (chartTail r s).eval (y-deltaIter r s) p := by
  induction p with
  | zero => simp [inverseChart, inverseIter]
  | succ p ih => simp [inverseChart, inverseIter, ih]

theorem inverse_fermat_chart (r z : ℤ) (s p : ℕ) :
    (inverseChart r s p).eval (deltaIter (r + 2^s*z) s) ≡ z [ZMOD (2 : ℤ)^p] := by
  rw [eval_inverseChart, iterated_fermat_chart]
  have he : deltaIter r s + z + 2*(chartTail r s).eval z - deltaIter r s =
      z + 2*(chartTail r s).eval z := by ring
  rw [he]
  obtain ⟨q,hq⟩ := inverseIter_error _ (polynomial_divisibilityPreserving (chartTail r s)) z p
  exact (Int.modEq_of_dvd ⟨q,hq⟩).symm

/-- An ordinary power selects parity as a literal bit at every requested
width. The exponent may be large; this is an unbounded-size capability lemma. -/
theorem parity_power (x : ℤ) (p : ℕ) :
    x ^ (2^p) ≡ (if x ≡ 0 [ZMOD 2] then 0 else 1) [ZMOD (2 : ℤ)^p] := by
  by_cases he : x ≡ 0 [ZMOD 2]
  · rw [if_pos he]
    obtain ⟨v,hv⟩ := Int.modEq_zero_iff_dvd.mp he
    rw [hv, mul_pow]
    exact (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (Nat.le_of_lt (Nat.lt_two_pow_self))) _).modEq_zero_int
  · rw [if_neg he]
    have hodd : x ≡ 1 [ZMOD 2] := by
      change x % 2 = 1
      change ¬ x % 2 = 0 % 2 at he
      omega
    have hstrong (q : ℕ) : x^(2^q) ≡ 1 [ZMOD (2 : ℤ)^(q+1)] := by
      induction q with
      | zero => simpa using hodd
      | succ q ih =>
        obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp ih.symm
        apply Int.ModEq.symm
        apply Int.modEq_iff_add_fac.mpr
        refine ⟨v + 2^q * v^2, ?_⟩
        rw [pow_succ (2 : ℕ), pow_mul, hv]
        ring
    exact (hstrong p).of_dvd (pow_dvd_pow 2 (by omega))

#print axioms iterated_fermat_chart
#print axioms fermat_next_digit_iff
#print axioms inverse_fermat_chart
#print axioms parity_power

end Paper7.FinitePrecision
