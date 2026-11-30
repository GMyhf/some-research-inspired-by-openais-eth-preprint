import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Finite Newton coefficient extraction and the wrap jump in the selected
creation-time Smith block. The complete valuation, local-DAG and finite-word
complexity theorems are proved in the companion text. -/
namespace PrecisionAlgebra

/-- Repeated forward differences on integer sequences. -/
def difference : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, x => f x
  | n + 1, f, x => difference n (fun y => f (y+1) - f y) x

lemma difference_zero (n x : ℕ) : difference n (fun _ => 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [difference] using ih

lemma difference_smul (n : ℕ) (b : ℤ) (f : ℕ → ℤ) (x : ℕ) :
    difference n (fun y => b * f y) x = b * difference n f x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simpa only [difference, mul_sub] using ih (fun y => f (y+1) - f y)

lemma difference_add (n : ℕ) (f g : ℕ → ℤ) (x : ℕ) :
    difference n (fun y => f y + g y) x = difference n f x + difference n g x := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [difference]
    convert ih (fun y => f (y+1)-f y) (fun y => g (y+1)-g y) using 2
    funext y
    ring

/-- Pascal's identity lowers a binomial coordinate by one at a time. -/
theorem difference_choose (n k x : ℕ) :
    difference n (fun y => (y.choose k : ℤ)) x =
      if n ≤ k then (x.choose (k-n) : ℤ) else 0 := by
  induction n generalizing k with
  | zero => simp [difference]
  | succ n ih =>
    cases k with
    | zero => simp [difference, difference_zero]
    | succ k =>
      have h : (fun y : ℕ => (((y+1).choose (k+1) : ℕ) : ℤ) - y.choose (k+1)) =
          (fun y : ℕ => (y.choose k : ℤ)) := by
        funext y
        simp [Nat.choose_succ_succ']
      simp only [difference, h, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      exact ih k

/-- The integer falling-power evaluation basis is diagonal after differences. -/
theorem difference_falling_zero (n k : ℕ) :
    difference n (fun y => (y.descFactorial k : ℤ)) 0 =
      if n = k then (k.factorial : ℤ) else 0 := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    difference_smul, difference_choose]
  by_cases h : n = k
  · subst n
    simp
  · by_cases hle : n ≤ k
    · have hk : 0 < k - n := by omega
      have hz : (0 : ℕ).choose (k-n) = 0 := Nat.choose_eq_zero_of_lt hk
      simp [h, hle, hz]
    · simp [h, hle]

/-- A directly checkable version of the factorial-divisibility obstruction in P1. -/
theorem factorial_dvd_difference_sum (n : ℕ) (s : Finset ℕ) (a : ℕ → ℤ) :
    (n.factorial : ℤ) ∣ difference n (fun y => ∑ k ∈ s, a k * (y.descFactorial k : ℤ)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [difference_zero]
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk, difference_add, difference_smul, difference_falling_zero]
    apply dvd_add ?_ ih
    by_cases h : n = k
    · subst k
      simp
    · simp [h]

/-- The first s levels of the binary factorial content, by successive halving. -/
def cutContent : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s+1, n => n/2 + cutContent s (n/2)

lemma cutContent_zero (s : ℕ) : cutContent s 0 = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simpa [cutContent] using ih

lemma cutContent_mono (s n m : ℕ) (hn : n ≤ m) : cutContent s n ≤ cutContent s m := by
  induction s generalizing n m with
  | zero => rfl
  | succ s ih =>
    exact Nat.add_le_add (Nat.div_le_div_right hn) (ih _ _ (Nat.div_le_div_right hn))

/-- First index at which local factorial valuation can miss a higher level. -/
theorem cutContent_boundary (s : ℕ) : cutContent s (2^(s+1)) + 2 = 2^(s+1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have half : 2^(s+1+1) / 2 = 2^(s+1) := by rw [pow_succ]; simp
    simp only [cutContent, half]
    rw [Nat.add_assoc, ih, pow_succ (2:ℕ) (s+1)]
    omega

/-- When all levels above s are empty, truncating has no cost. -/
theorem cutContent_stable_below (s k n : ℕ) (hn : n < 2^(s+1)) :
    cutContent (s+k) n = cutContent s n := by
  induction s generalizing n with
  | zero =>
    have hz : n/2 = 0 := by norm_num at hn; omega
    cases k <;> simp [cutContent, hz, cutContent_zero]
  | succ s ih =>
    rw [Nat.succ_add]
    simp only [cutContent]
    have hh : n / 2 < 2^(s+1) := by
      rw [pow_succ (2:ℕ) (s+1)] at hn
      omega
    rw [ih (n/2) hh]

/-- Large-index branch of the refinement argument, with no factorial hypotheses. -/
theorem large_index_covers_division (s a n : ℕ) (ha : a+2 ≤ 2^(s+1))
    (hn : 2^(s+1) ≤ n) : a ≤ cutContent s n := by
  have hp := cutContent_boundary s
  have hm := cutContent_mono s _ _ hn
  omega

/-- A one-wrap formula, including the equality point. -/
lemma emod_one_wrap (z m : ℤ) (hz : 0 ≤ z) (hl : z < 2*m) :
    z % m = z - (if m ≤ z then m else 0) := by
  by_cases hc : m ≤ z
  · simp only [if_pos hc]
    calc
      z % m = (z-m) % m := (Int.sub_emod_right z m).symm
      _ = z-m := Int.emod_eq_of_lt (by omega) (by omega)
  · simp [hc, Int.emod_eq_of_lt hz (by omega : z < m)]

/-- The first row difference of the cyclic sawtooth detects exactly one wrap. -/
theorem wrapped_row (m i j : ℤ) (hi : 1 ≤ i) (hi' : i < m) (hj : 0 ≤ j) (hj' : j < m) :
    (i+j) % m - (i-1+j) % m = 1 - (if i+j = m then m else 0) := by
  rw [emod_one_wrap (i+j) m (by omega) (by omega),
      emod_one_wrap (i-1+j) m (by omega) (by omega)]
  split_ifs <;> omega

/-- The selected canonical matrix displays an anti-identity after two contrasts. -/
theorem selected_contrasts (B A m i j : ℤ) (hi : 1 ≤ i) (hi' : i < m)
    (hj : 1 ≤ j) (hj' : j < m) :
    let K := fun u v : ℤ => B*(1 + A*((u+v) % m))
    (K i j-K (i-1) j)-(K i 0-K (i-1) 0) =
      if i+j=m then -(B*A*m) else 0 := by
  dsimp only
  have h1 := wrapped_row m i j hi hi' (by omega) hj'
  have h0 := wrapped_row m i 0 hi hi' (by omega) (by omega)
  have hn : i+0 ≠ m := by omega
  simp only [if_neg hn, sub_zero] at h0
  by_cases hh : i+j=m
  · simp only [if_pos hh] at h1 ⊢
    linear_combination (B*A)*h1 - (B*A)*h0
  · simp only [if_neg hh, sub_zero] at h1 ⊢
    linear_combination (B*A)*h1 - (B*A)*h0

end PrecisionAlgebra

#print axioms PrecisionAlgebra.difference_zero
#print axioms PrecisionAlgebra.difference_smul
#print axioms PrecisionAlgebra.difference_add
#print axioms PrecisionAlgebra.difference_choose
#print axioms PrecisionAlgebra.difference_falling_zero
#print axioms PrecisionAlgebra.factorial_dvd_difference_sum
#print axioms PrecisionAlgebra.cutContent_zero
#print axioms PrecisionAlgebra.cutContent_mono
#print axioms PrecisionAlgebra.cutContent_boundary
#print axioms PrecisionAlgebra.cutContent_stable_below
#print axioms PrecisionAlgebra.large_index_covers_division
#print axioms PrecisionAlgebra.emod_one_wrap
#print axioms PrecisionAlgebra.wrapped_row
#print axioms PrecisionAlgebra.selected_contrasts
