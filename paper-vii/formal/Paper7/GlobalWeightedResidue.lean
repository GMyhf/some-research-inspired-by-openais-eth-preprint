import Paper7.FinitePrecisionExposedDigit
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Int.ModEq

/-! The signed integer bit in GB5 is the bit of the canonical residue.
The proof reduces signed weights modulo the same public power of two;
the original 2-adic divisibility is retained even when that residue is zero.
-/
namespace Paper7.GlobalWeighted
open scoped BigOperators
open Polynomial

def residue (j : ℕ) (z : ℤ) : ℕ := (z % (2^(j+1) : ℤ)).toNat

def signedBit (j : ℕ) (z : ℤ) : Bool := (residue j z).testBit j

theorem residue_cast (j : ℕ) (z : ℤ) :
    (residue j z : ℤ) = z % (2^(j+1) : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_ne_zero _ (by decide)))

theorem residue_natural (j n : ℕ) : residue j (n : ℤ) = n % 2^(j+1) := by
  unfold residue
  have hp : (2^(j+1) : ℤ) = ((2^(j+1) : ℕ) : ℤ) := by norm_cast
  rw [hp, ← Int.natCast_emod, Int.toNat_natCast]

theorem signedBit_natural (j n : ℕ) : signedBit j (n : ℤ) = n.testBit j := by
  simp [signedBit, residue_natural]

theorem residue_congr (j : ℕ) (z : ℤ) :
    Int.ModEq (2^(j+1)) (residue j z : ℤ) z := by
  rw [residue_cast]
  exact Int.mod_modEq ..

theorem signedBit_congr (j : ℕ) (a b : ℤ)
    (h : Int.ModEq (2^(j+1)) a b) : signedBit j a = signedBit j b := by
  unfold signedBit residue
  rw [h.eq]

def weightPrice (z : ℤ) : ℕ := 2^(padicValInt 2 z)

theorem weightPrice_positive (z : ℤ) : 0 < weightPrice z := by
  exact pow_pos (by decide) _

theorem price_divides_residue (j : ℕ) (z : ℤ) : weightPrice z ∣ residue j z := by
  have hz : (2 : ℤ)^(padicValInt 2 z) ∣ z := padicValInt_dvd z
  by_cases h : padicValInt 2 z ≤ j+1
  · have hm : (2 : ℤ)^(padicValInt 2 z) ∣ 2^(j+1) := pow_dvd_pow 2 h
    have hd : (2 : ℤ)^(padicValInt 2 z) ∣ z % (2^(j+1) : ℤ) := by
      rw [Int.emod_def]
      exact dvd_sub hz (dvd_mul_of_dvd_left hm _)
    rw [← residue_cast] at hd
    exact_mod_cast hd
  · have hm : (2 : ℤ)^(j+1) ∣ z :=
      (pow_dvd_pow 2 (by omega : j+1 ≤ padicValInt 2 z)).trans hz
    simp [residue, Int.emod_eq_zero_of_dvd hm]

theorem frobenius (v : ℕ) :
    ((1+X : (ZMod 2)[X])^(2^v)) = 1+X^(2^v) := by
  simpa using add_pow_char_pow (1 : (ZMod 2)[X]) X 2 v

theorem price_divides_factor (j : ℕ) (z : ℤ) :
    (X : (ZMod 2)[X])^(weightPrice z) ∣ (1+X)^(residue j z)-1 := by
  obtain ⟨k, hk⟩ := price_divides_residue j z
  rw [hk, pow_mul]
  unfold weightPrice
  rw [frobenius]
  have hd := _root_.sub_dvd_pow_sub_pow
    (1+(X : (ZMod 2)[X])^(2^(padicValInt 2 z))) (1 : (ZMod 2)[X]) k
  rw [one_pow, add_sub_cancel_left] at hd
  exact hd

theorem binary_coefficient (n j : ℕ) :
    (((1+X : (ZMod 2)[X])^n).coeff (2^j)) = if n.testBit j then 1 else 0 := by
  rw [coeff_one_add_X_pow]
  have h := ExposedDigit.choose_bit n j
  have cast : ((n.choose (2^j) : ℕ) : ZMod 2) = ((n.choose (2^j)%2 : ℕ) : ZMod 2) := by
    simp
  rw [cast, h]
  split <;> norm_num

variable {A : Type*} [DecidableEq A]

def integerSum (s : Finset A) (c : ℤ) (w : A → ℤ) (b : A → Bool) : ℤ :=
  c + ∑ a ∈ s, if b a then w a else 0

def naturalSum (j : ℕ) (s : Finset A) (c : ℤ) (w : A → ℤ) (b : A → Bool) : ℕ :=
  residue j c + ∑ a ∈ s, if b a then residue j (w a) else 0

theorem sum_congr (j : ℕ) (s : Finset A) (c : ℤ) (w : A → ℤ) (b : A → Bool) :
    Int.ModEq (2^(j+1)) (naturalSum j s c w b : ℤ) (integerSum s c w b) := by
  unfold naturalSum integerSum
  push_cast
  apply (residue_congr j c).add
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    apply Int.ModEq.add _ ih
    cases b a <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact Int.ModEq.refl 0
    · exact residue_congr j (w a)

theorem sum_bit (j : ℕ) (s : Finset A) (c : ℤ) (w : A → ℤ) (b : A → Bool) :
    signedBit j (integerSum s c w b) = (naturalSum j s c w b).testBit j :=
  (signedBit_congr j _ _ (sum_congr j s c w b).symm).trans (signedBit_natural ..)

#print axioms price_divides_factor
#print axioms sum_bit
end Paper7.GlobalWeighted
