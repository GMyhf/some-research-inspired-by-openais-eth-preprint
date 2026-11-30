import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Boolean evaluation has an additive interpolating right inverse, but it
has no ring-homomorphic right inverse into a polynomial ring over a domain
or over any positive-precision binary word ring. The latter ring is not a
domain; its nilpotent reduction kernel is proved explicitly below. -/

namespace Paper7.BooleanSection

open scoped BigOperators
open MvPolynomial

variable {σ R B : Type*} [CommRing R]

def bitValue (b : Bool) : R := if b then 1 else 0

def booleanEval : MvPolynomial σ R →+* ((σ → Bool) → R) :=
  Pi.ringHom (fun u => eval (fun i => bitValue (R := R) (u i)))

noncomputable def selector [Fintype σ] (u : σ → Bool) : MvPolynomial σ R :=
  ∏ i : σ, if u i then X i else 1 - X i

theorem eval_selector [Fintype σ] (u v : σ → Bool) :
    booleanEval (selector (R := R) u) v = if u = v then 1 else 0 := by
  classical
  change eval (fun i => bitValue (v i)) _ = _
  simp only [selector, map_prod]
  by_cases h : u = v
  · subst v
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    cases hu : u i <;> simp [hu, bitValue]
  · rw [if_neg h]
    have hi : ∃ i, u i ≠ v i := by
      by_contra hn
      apply h
      funext i
      exact Classical.not_not.mp (fun hh => hn ⟨i, hh⟩)
    obtain ⟨i, hi⟩ := hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hu : u i <;> cases hv : v i <;> simp_all [bitValue]

noncomputable def interpolate [Fintype σ] (f : (σ → Bool) → R) : MvPolynomial σ R := by
  classical
  exact ∑ u : σ → Bool, C (f u) * selector u

theorem evaluate_interpolate [Fintype σ] (f : (σ → Bool) → R) :
    booleanEval (interpolate f) = f := by
  classical
  funext v
  change eval (fun i => bitValue (v i)) (interpolate f) = f v
  simp only [interpolate, map_sum, map_mul, eval_C]
  have hs (u : σ → Bool) :
      eval (fun i => bitValue (v i)) (selector (R := R) u) = if u = v then 1 else 0 :=
    eval_selector u v
  simp_rw [hs]
  simp

theorem booleanEval_surjective [Fintype σ] :
    Function.Surjective (booleanEval (σ := σ) (R := R)) := by
  intro f
  exact ⟨interpolate f, evaluate_interpolate f⟩

theorem idempotent_zero_or_one [CommRing B] [IsDomain B]
    (b : B) (hb : b * b = b) : b = 0 ∨ b = 1 := by
  have h : b * (b - 1) = 0 := by rw [mul_sub, mul_one, hb, sub_self]
  exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp

theorem function_ring_no_section [Nontrivial R] [CommRing B]
    (hB : ∀ b : B, b * b = b → b = 0 ∨ b = 1)
    (i : σ) (q : B →+* ((σ → Bool) → R))
    (s : ((σ → Bool) → R) →+* B) : ¬ Function.LeftInverse q s := by
  intro h
  let e : (σ → Bool) → R := fun u => bitValue (u i)
  have he : e * e = e := by
    funext u
    cases hu : u i <;> simp [e, bitValue, hu]
  have hse : s e * s e = s e := by rw [← map_mul, he]
  rcases hB (s e) hse with h0 | h1
  · have hz : e = 0 := by rw [← h e, h0, map_zero]
    have hf := congrFun hz (fun _ => true)
    simp [e, bitValue] at hf
  · have ho : e = 1 := by rw [← h e, h1, map_one]
    have hf := congrFun ho (fun _ => false)
    simp [e, bitValue] at hf

theorem domain_no_boolean_section [IsDomain R] (i : σ)
    (s : ((σ → Bool) → R) →+* MvPolynomial σ R) :
    ¬ Function.LeftInverse booleanEval s :=
  function_ring_no_section idempotent_zero_or_one i booleanEval s

section BinaryWords

variable (p : ℕ) (hp : 0 < p)
include hp

def reduceBinary : ZMod (2 ^ p) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (Nat.ne_of_gt hp)) (ZMod 2)

theorem reduceBinary_zero_iff (a : ZMod (2 ^ p)) :
    reduceBinary p hp a = 0 ↔ (2 : ZMod (2 ^ p)) ∣ a := by
  letI : NeZero (2 ^ p) := ⟨pow_ne_zero _ (by decide)⟩
  constructor
  · intro h
    have hh : ((a.val : ℕ) : ZMod 2) = 0 := by
      calc
        (a.val : ZMod 2) = reduceBinary p hp (a.val : ZMod (2^p)) :=
          (map_natCast (reduceBinary p hp) a.val).symm
        _ = reduceBinary p hp a := by rw [ZMod.natCast_zmod_val]
        _ = 0 := h
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff a.val 2).mp hh
    refine ⟨k, ?_⟩
    rw [← ZMod.natCast_zmod_val a, hk]
    simp
  · rintro ⟨b, rfl⟩
    rw [map_mul]
    have h2 : reduceBinary p hp (2 : ZMod (2^p)) = 0 := by
      change reduceBinary p hp ((2 : ℕ) : ZMod (2^p)) = 0
      rw [map_natCast]
      exact ZMod.natCast_self 2
    rw [h2, zero_mul]

theorem binary_map_kernel_nilpotent (f : MvPolynomial σ (ZMod (2 ^ p)))
    (hf : MvPolynomial.map (reduceBinary p hp) f = 0) : IsNilpotent f := by
  obtain ⟨g, hg⟩ := (C_dvd_iff_map_hom_eq_zero (reduceBinary p hp) 2
    (reduceBinary_zero_iff p hp) f).mpr hf
  refine ⟨p, ?_⟩
  rw [hg, mul_pow, ← map_pow]
  have hz : (2 : ZMod (2 ^ p)) ^ p = 0 := by
    exact_mod_cast ZMod.natCast_self (2^p)
  rw [hz, map_zero, zero_mul]

theorem binary_polynomial_idempotents (f : MvPolynomial σ (ZMod (2 ^ p)))
    (hf : f * f = f) : f = 0 ∨ f = 1 := by
  let φ : MvPolynomial σ (ZMod (2^p)) →+* MvPolynomial σ (ZMod 2) :=
    MvPolynomial.map (reduceBinary p hp)
  have him : φ f * φ f = φ f := by rw [← map_mul, hf]
  rcases idempotent_zero_or_one (φ f) him with h0 | h1
  · exact Or.inl (IsIdempotentElem.eq_zero_of_isNilpotent hf
      (binary_map_kernel_nilpotent p hp f h0))
  · have hid : (1 - f) * (1 - f) = 1 - f := by
      calc
        (1 - f) * (1 - f) = 1 - 2 * f + f * f := by ring
        _ = 1 - f := by rw [hf]; ring
    have hz : φ (1 - f) = 0 := by rw [map_sub, map_one, h1, sub_self]
    have he := IsIdempotentElem.eq_zero_of_isNilpotent hid
      (binary_map_kernel_nilpotent p hp (1-f) hz)
    exact Or.inr (sub_eq_zero.mp he).symm

theorem binary_no_boolean_section (i : σ)
    (s : ((σ → Bool) → ZMod (2 ^ p)) →+* MvPolynomial σ (ZMod (2 ^ p))) :
    ¬ Function.LeftInverse booleanEval s := by
  have hpow : 1 < 2 ^ p := one_lt_pow₀ (by decide) (Nat.ne_of_gt hp)
  letI : Fact (1 < 2 ^ p) := ⟨hpow⟩
  exact function_ring_no_section (binary_polynomial_idempotents p hp) i booleanEval s

end BinaryWords

#print axioms eval_selector
#print axioms evaluate_interpolate
#print axioms booleanEval_surjective
#print axioms idempotent_zero_or_one
#print axioms function_ring_no_section
#print axioms domain_no_boolean_section
#print axioms reduceBinary_zero_iff
#print axioms binary_map_kernel_nilpotent
#print axioms binary_polynomial_idempotents
#print axioms binary_no_boolean_section

end Paper7.BooleanSection
