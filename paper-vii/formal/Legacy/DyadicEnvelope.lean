import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The finite optimization core of the block-query cost theorem.
This module proves a dyadic lower-envelope identity and the weighted
covering inequality. It does not axiomatize an oracle algorithm or assert
that arbitrary circuit computations obey the block-query model. -/

namespace NativeComplexity.DyadicEnvelope

noncomputable def prefixMin (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => min (prefixMin f n) (f (n + 1))

theorem prefixMin_le (f : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) :
    prefixMin f n ≤ f k := by
  induction n with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      exact le_rfl
  | succ n ih =>
      by_cases hk : k ≤ n
      · exact (min_le_left _ _).trans (ih hk)
      · have he : k = n + 1 := by omega
        subst k
        exact min_le_right _ _

theorem le_prefixMin (f : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (h : ∀ k ≤ n, a ≤ f k) : a ≤ prefixMin f n := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
      exact le_min (ih (fun k hk => h k (by omega))) (h (n + 1) le_rfl)

theorem prefixMin_antitone (f : ℕ → ℝ) : Antitone (prefixMin f) := by
  intro m n hmn
  apply le_prefixMin
  intro k hk
  exact prefixMin_le f (hk.trans hmn)

theorem prefixMin_idempotent (f : ℕ → ℝ) (n : ℕ) :
    prefixMin (prefixMin f) n = prefixMin f n := by
  apply le_antisymm
  · exact prefixMin_le (prefixMin f) le_rfl
  · apply le_prefixMin
    intro k hk
    exact prefixMin_antitone f hk

theorem prefixMin_attained (f : ℕ → ℝ) (n : ℕ) :
    ∃ d ≤ n, prefixMin f n = f d := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
      by_cases h : prefixMin f n ≤ f (n + 1)
      · obtain ⟨d, hd, he⟩ := ih
        exact ⟨d, by omega, (min_eq_left h).trans he⟩
      · exact ⟨n + 1, le_rfl, min_eq_right (le_of_not_ge h)⟩

noncomputable def envelope (cost : ℕ → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * prefixMin (fun d => cost d / (2 : ℝ) ^ d) n

theorem envelope_density (cost : ℕ → ℝ) (n : ℕ) :
    envelope cost n / (2 : ℝ) ^ n =
      prefixMin (fun d => cost d / (2 : ℝ) ^ d) n := by
  unfold envelope
  have hn : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_div_cancel_left₀ _ hn

theorem envelope_idempotent (cost : ℕ → ℝ) (n : ℕ) :
    envelope (envelope cost) n = envelope cost n := by
  unfold envelope
  have hfun : (fun d => (2 : ℝ) ^ d *
      prefixMin (fun k => cost k / (2 : ℝ) ^ k) d / (2 : ℝ) ^ d) =
      prefixMin (fun k => cost k / (2 : ℝ) ^ k) := by
    funext d
    exact envelope_density cost d
  rw [hfun, prefixMin_idempotent]

theorem envelope_le_candidate (cost : ℕ → ℝ) {d n : ℕ} (h : d ≤ n) :
    envelope cost n ≤ (2 : ℝ) ^ n * (cost d / (2 : ℝ) ^ d) := by
  exact mul_le_mul_of_nonneg_left (prefixMin_le _ h) (pow_nonneg (by norm_num) _)

theorem envelope_greatest_lower_bound (cost : ℕ → ℝ) (n : ℕ) (a : ℝ)
    (h : ∀ d ≤ n, a ≤ (2 : ℝ) ^ n * (cost d / (2 : ℝ) ^ d)) :
    a ≤ envelope cost n := by
  have hp : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) _
  have hr : a / (2 : ℝ) ^ n ≤ prefixMin (fun d => cost d / (2 : ℝ) ^ d) n := by
    apply le_prefixMin
    intro d hd
    exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using h d hd)
  simpa [envelope, mul_comm] using (div_le_iff₀ hp).mp hr

theorem dyadic_candidate (cost : ℕ → ℝ) {d n : ℕ} (h : d ≤ n) :
    (2 : ℝ) ^ n * (cost d / (2 : ℝ) ^ d) = (2 : ℝ) ^ (n - d) * cost d := by
  have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - d) * (2 : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hp, mul_assoc, mul_comm ((2 : ℝ) ^ d)]
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]

theorem envelope_attained (cost : ℕ → ℝ) (n : ℕ) :
    ∃ d ≤ n, envelope cost n = (2 : ℝ) ^ (n - d) * cost d := by
  obtain ⟨d, hd, he⟩ := prefixMin_attained (fun k => cost k / (2 : ℝ) ^ k) n
  exact ⟨d, hd, (congrArg (fun x => (2 : ℝ) ^ n * x) he).trans (dyadic_candidate cost hd)⟩

theorem weighted_cover_lower_bound {ι : Type*} (s : Finset ι)
    (capacity cost : ι → ℝ) (a demand : ℝ)
    (ha : 0 ≤ a) (hc : demand ≤ ∑ i ∈ s, capacity i)
    (hl : ∀ i ∈ s, a * capacity i ≤ cost i) :
    a * demand ≤ ∑ i ∈ s, cost i := by
  calc
    a * demand ≤ a * ∑ i ∈ s, capacity i := mul_le_mul_of_nonneg_left hc ha
    _ = ∑ i ∈ s, a * capacity i := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ s, cost i := Finset.sum_le_sum hl

theorem optimal_cover_lower_bound {ι : Type*} (s : Finset ι)
    (cost : ℕ → ℝ) (dimension : ι → ℕ) (n : ℕ)
    (hcost : ∀ d ≤ n, 0 ≤ cost d)
    (hdim : ∀ i ∈ s, dimension i ≤ n)
    (hcover : (2 : ℝ) ^ n ≤ ∑ i ∈ s, (2 : ℝ) ^ dimension i) :
    envelope cost n ≤ ∑ i ∈ s, cost (dimension i) := by
  let a := prefixMin (fun d => cost d / (2 : ℝ) ^ d) n
  have ha : 0 ≤ a := by
    apply le_prefixMin
    intro d hd
    exact div_nonneg (hcost d hd) (pow_nonneg (by norm_num) _)
  have hl : ∀ i ∈ s, a * (2 : ℝ) ^ dimension i ≤ cost (dimension i) := by
    intro i hi
    have hp : (0 : ℝ) < 2 ^ dimension i := pow_pos (by norm_num) _
    exact (le_div_iff₀ hp).mp (prefixMin_le _ (hdim i hi))
  simpa [envelope, a, mul_comm] using
    weighted_cover_lower_bound s (fun i => (2 : ℝ) ^ dimension i)
      (fun i => cost (dimension i)) a ((2 : ℝ) ^ n) ha hcover hl

#print axioms prefixMin_le
#print axioms le_prefixMin
#print axioms prefixMin_antitone
#print axioms prefixMin_idempotent
#print axioms prefixMin_attained
#print axioms envelope_density
#print axioms envelope_idempotent
#print axioms envelope_le_candidate
#print axioms envelope_greatest_lower_bound
#print axioms dyadic_candidate
#print axioms envelope_attained
#print axioms weighted_cover_lower_bound
#print axioms optimal_cover_lower_bound

end NativeComplexity.DyadicEnvelope
