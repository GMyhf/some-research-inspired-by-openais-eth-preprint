import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-! Two distinct positive vertex counts cannot yield the same bare permission
file length when their candidate copy counts lie between consecutive squared
integer bounds with nondecreasing lower endpoint. -/
namespace Paper7.OrdinaryMenuPermissionLengths

private theorem gap {a b c h : ℕ} (positive : 0 < c) (order : a < b)
    (low : h ^ 2 < c * a ^ 2) (high : c * b ^ 2 ≤ (h + 1) ^ 2 + 1) : False := by
  have scale : a ≤ c * a := Nat.le_mul_of_pos_left a positive
  have square : c * a ^ 2 ≤ (c * a) ^ 2 := calc
    c * a ^ 2 = c * a * a := by ring
    _ ≤ c * a * (c * a) := Nat.mul_le_mul_left _ scale
    _ = (c * a) ^ 2 := by ring
  have above : h < c * a := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (low.trans_le square)
  have wide := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_of_lt order) 2)
  have expand : c * (a + 1) ^ 2 = c * a ^ 2 + 2 * (c * a) + c := by ring
  have top : (h + 1) ^ 2 = h ^ 2 + 2*h + 1 := by ring
  rw [top] at high
  change c * (a + 1) ^ 2 ≤ c * b ^ 2 at wide
  rw [expand] at wide
  omega

private theorem unequal {n m k j h : ℕ} (n_pos : 0 < n) (order : n < m)
    (low : h ^ 2 ≤ j) (high : k ≤ (h + 1) ^ 2)
    (same : n ^ 2 * (k + 1) = m ^ 2 * (j + 1)) : False := by
  obtain ⟨g, a, b, g_pos, cop, en, em⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left m n_pos)
  have ab : a < b := Nat.lt_of_mul_lt_mul_right (en ▸ em ▸ order)
  have a_pos : 0 < a := by
    by_contra! zero
    have eq_zero : a = 0 := by omega
    simp [en,eq_zero] at n_pos
  have eq_ : a ^ 2 * (k + 1) = b ^ 2 * (j + 1) := by
    apply Nat.mul_left_cancel (Nat.pow_pos g_pos (n:=2))
    calc
      g ^ 2 * (a ^ 2 * (k + 1)) = n ^ 2 * (k + 1) := by rw [en]; ring
      _ = m ^ 2 * (j + 1) := same
      _ = g ^ 2 * (b ^ 2 * (j + 1)) := by rw [em]; ring
  have divides : a ^ 2 ∣ b ^ 2 * (j + 1) := eq_ ▸ dvd_mul_right _ _
  obtain ⟨c, jc⟩ := (cop.pow 2 2).dvd_of_dvd_mul_left divides
  have kc : k + 1 = c * b ^ 2 := by
    apply Nat.mul_left_cancel (Nat.pow_pos a_pos (n:=2))
    calc
      _ = b ^ 2 * (j + 1) := eq_
      _ = _ := by rw [jc]; ring
  have positive : 0 < c := by
    by_contra! zero
    have ez : c = 0 := by omega
    simp [ez] at jc
  have bot : h ^ 2 < c * a ^ 2 := by rw [Nat.mul_comm,←jc];omega
  have hi : c * b ^ 2 ≤ (h + 1) ^ 2 + 1 := by rw [←kc];omega
  exact gap positive ab bot hi

theorem unique {f : ℕ → ℕ} (mono : Monotone f) {n m k j : ℕ}
    (np : 0 < n) (mp : 0 < m)
    (kn : (f n)^2 ≤ k) (nk : k ≤ (f n + 1)^2)
    (jm : (f m)^2 ≤ j) (mj : j ≤ (f m + 1)^2)
    (eq_ : n^2 * (k+1) = m^2 * (j+1)) : n = m ∧ k = j := by
  rcases lt_trichotomy n m with lt | same | gt
  · exact (unequal np lt ((Nat.pow_le_pow_left (mono lt.le) 2).trans jm) nk eq_).elim
  · subst m
    exact ⟨rfl,Nat.succ.inj (Nat.mul_left_cancel (Nat.pow_pos np (n:=2)) eq_)⟩
  · exact (unequal mp gt ((Nat.pow_le_pow_left (mono gt.le) 2).trans kn) mj eq_.symm).elim

#print axioms unique
end Paper7.OrdinaryMenuPermissionLengths
