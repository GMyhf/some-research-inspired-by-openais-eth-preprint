import Paper7.FinitePrecisionWord
import Paper7.FiniteThreshold
import Mathlib.Tactic.Linarith

/-! Canonical word realization of the ordered comparison by a public
exact shift, including the numerator's range and divisibility. -/

namespace Paper7.ComparisonWord

open FinitePrecision

def carrier (p a b : ℕ) : ℕ := a+2^p-b

theorem carrier_range (p a b : ℕ) (ha : a<2^p) (hb : b<2^p) :
    1≤carrier p a b ∧ carrier p a b<2^(p+1) := by
  have hp : 0<2^p := Nat.two_pow_pos p
  simp only [carrier,pow_succ]
  omega

theorem high_bit (p a b : ℕ) (ha : a<2^p) (hb : b<2^p) :
    carrier p a b / 2^p=if b≤a then 1 else 0 := by
  have hp : 0<2^p := Nat.two_pow_pos p
  have hr := carrier_range p a b ha hb
  by_cases h : b≤a
  · rw [if_pos h]
    have hlo : 2^p≤carrier p a b := by unfold carrier; omega
    exact Nat.div_eq_of_lt_le (by omega) (by simpa [pow_succ,Nat.mul_comm] using hr.2)
  · rw [if_neg h]
    apply Nat.div_eq_of_lt
    unfold carrier
    omega

def fullWord (p a b : ℕ) : Word (p+1) := (a:Word (p+1))+(2^p:ℕ)-(b:Word (p+1))

def numerator (p a b : ℕ) : Word (p+1) :=
  fullWord p a b - ((fullWord p a b).val % 2^p : ℕ)

theorem fullWord_value (p a b : ℕ) (ha : a<2^p) (hb : b<2^p) :
    (fullWord p a b).val=carrier p a b := by
  have hle : b≤a+2^p := by omega
  have he : fullWord p a b=(carrier p a b:ℕ) := by
    simp [fullWord,carrier,Nat.cast_sub hle]
  rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt (carrier_range p a b ha hb).2]

theorem numerator_value (p a b : ℕ) (ha : a<2^p) (hb : b<2^p) :
    (numerator p a b).val=2^p*(if b≤a then 1 else 0) := by
  have hv := fullWord_value p a b ha hb
  have hm : carrier p a b % 2^p≤carrier p a b := Nat.mod_le _ _
  have hn : carrier p a b-carrier p a b%2^p=
      2^p*(if b≤a then 1 else 0) := by
    have h := Nat.mod_add_div (carrier p a b) (2^p)
    rw [high_bit p a b ha hb] at h
    omega
  have he : numerator p a b=(carrier p a b-carrier p a b%2^p : ℕ) := by
    unfold numerator
    rw [hv,Nat.cast_sub hm]
    congr 1
    exact (ZMod.natCast_zmod_val (fullWord p a b)).symm.trans (congrArg Nat.cast hv)
  rw [he,ZMod.val_natCast,hn,Nat.mod_eq_of_lt]
  split_ifs <;> simp [pow_succ]

theorem exact_comparison (p a b : ℕ) (ha : a<2^p) (hb : b<2^p) :
    2^p ∣ (numerator p a b).val ∧
      publicShift 1 p (numerator p a b)=(if b≤a then 1 else 0 : Word 1) := by
  rw [numerator_value p a b ha hb]
  refine ⟨dvd_mul_right _ _, ?_⟩
  unfold publicShift
  rw [numerator_value p a b ha hb,Nat.mul_div_right _ (Nat.two_pow_pos p)]
  split_ifs <;> rfl

#print axioms carrier_range
#print axioms high_bit
#print axioms fullWord_value
#print axioms numerator_value
#print axioms exact_comparison

end Paper7.ComparisonWord
