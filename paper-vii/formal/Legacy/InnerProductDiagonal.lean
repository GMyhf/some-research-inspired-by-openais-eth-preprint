import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The integer zeta-diagonal identity for the canonical 0/1 bit of the
Boolean inner product. The resource and generator lower bounds are not
assumptions or conclusions of this module. -/

namespace NativeComplexity.PhaseDiagonal

variable {α : Type*} [DecidableEq α]

/-- The diagonal coefficient associated with a subset. -/
def diagonalWeight (s : Finset α) : ℤ :=
  if s = ∅ then 0 else (-2) ^ (s.card - 1)

theorem power_eq_indicator_add_weight (s : Finset α) :
    (-2 : ℤ) ^ s.card = (if s = ∅ then 1 else 0) + (-2) * diagonalWeight s := by
  by_cases h : s = ∅
  · subst s
    simp [diagonalWeight]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))
    simp [diagonalWeight, h, hk, pow_succ, mul_comm]

theorem phase_eq_weight_sum (s : Finset α) :
    (-1 : ℤ) ^ s.card = 1 + (-2) * ∑ t ∈ s.powerset, diagonalWeight t := by
  classical
  calc
    (-1 : ℤ) ^ s.card = ∑ t ∈ s.powerset, (-2 : ℤ) ^ t.card := by
      simpa using (Finset.prod_one_add (f := fun _ : α => (-2 : ℤ)) s)
    _ = ∑ t ∈ s.powerset,
        ((if t = ∅ then (1 : ℤ) else 0) + (-2) * diagonalWeight t) :=
      Finset.sum_congr rfl fun t _ => power_eq_indicator_add_weight t
    _ = 1 + (-2) * ∑ t ∈ s.powerset, diagonalWeight t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp

theorem parity_eq_weight_sum (s : Finset α) :
    (if Even s.card then (0 : ℤ) else 1) = ∑ t ∈ s.powerset, diagonalWeight t := by
  have h := phase_eq_weight_sum s
  rw [neg_one_pow_eq_ite] at h
  split_ifs at h ⊢ <;> linarith

/-- Each row-column entry of Z diag(d) Zᵀ is the ordinary canonical parity bit. -/
theorem innerProduct_zeta_diagonal (u x y : Finset α) (hx : x ⊆ u) :
    (if Even (x ∩ y).card then (0 : ℤ) else 1) =
      ∑ t ∈ u.powerset,
        (if t ⊆ x then (1 : ℤ) else 0) * diagonalWeight t *
        (if t ⊆ y then (1 : ℤ) else 0) := by
  classical
  rw [parity_eq_weight_sum]
  have hp : (x ∩ y).powerset = u.powerset.filter (fun t => t ⊆ x ∧ t ⊆ y) := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
    constructor
    · intro h
      exact ⟨h.1.trans hx, h⟩
    · exact fun h => h.2
  rw [hp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases htx : t ⊆ x <;> by_cases hty : t ⊆ y <;> simp [htx, hty]

/-- Surviving diagonal slots at precision p are precisely 1 ≤ |s| ≤ p. -/
theorem nonempty_diagonal_vanishes (p : ℕ) (s : Finset α) (hs : s.Nonempty) :
    ((diagonalWeight s : ℤ) : ZMod (2 ^ p)) = 0 ↔ p < s.card := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, diagonalWeight, if_neg hs.ne_empty,
    ← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_natCast, Int.natAbs_pow]
  change 2 ^ p ∣ 2 ^ (s.card - 1) ↔ p < s.card
  rw [Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
  have hc := Finset.card_pos.mpr hs
  omega

#print axioms power_eq_indicator_add_weight
#print axioms nonempty_diagonal_vanishes
#print axioms phase_eq_weight_sum
#print axioms parity_eq_weight_sum
#print axioms innerProduct_zeta_diagonal

end NativeComplexity.PhaseDiagonal
