import Paper7.AlgebraPermissionModularPolynomial
import Paper7.FinitePrecisionAugmentation

/-! Integer separated representatives of arbitrary response tables on one
genuine accumulating modular word, including nonlinear bit tests. -/

namespace Paper7.PermissionModularWord

open Finset Polynomial PermissionModularPolynomial FinitePrecision
open scoped BigOperators Polynomial Classical

def cutoff (w p : ℕ) := 2^(w+1)*p-1

def lift {q n : ℕ} (f : ZMod q → ZMod n) (x : ZMod q) : ℤ := (f x).val

noncomputable def differences (w p : ℕ) (f : ZMod (2^(w+1)) → ZMod (2^p)) (r : ℕ) : ℤ :=
  cyclicInt (2^(w+1)) r (lift f) 0

theorem tail (w p : ℕ) (hp : 0 < p) (f : ZMod (2^(w+1)) → ZMod (2^p))
    (r : ℕ) (high : cutoff w p < r) : (differences w p f r : ZMod (2^p)) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  have h : (p+1)*2^w ≤ r := by
    have budget : (p+1)*2^w ≤ (2^(w+1))*p := by
      rw [pow_succ]
      have t : p+1 ≤ 2*p := by omega
      exact (Nat.mul_le_mul_right (2^w) t).trans_eq (by ac_rfl)
    dsimp [cutoff] at high
    omega
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using cyclic_block_dvd w r (lift f) 0 p h

theorem newton (w p : ℕ) (hp : 0 < p) (f : ZMod (2^(w+1)) → ZMod (2^p)) (n : ℕ) :
    ((function (cutoff w p) (differences w p f) ((1+X:ℤ[X])^n) : ℤ) : ZMod (2^p)) = f (n : ZMod (2^(w+1))) := by
  let D := cutoff w p
  let term (r : ℕ) : ZMod (2^p) := (differences w p f r : ZMod (2^p)) * n.choose r
  have all' := shift_eq_sum_fwdDiff_iter (1 : ZMod (2^(w+1))) (lift f) n 0
  have all : f (n : ZMod (2^(w+1))) = ∑ r ∈ range (n+1), term r := by
    have e := congrArg (fun v : ℤ => (v : ZMod (2^p))) all'
    simpa [lift,term,differences,cyclicInt,nsmul_eq_mul,mul_comm] using e
  unfold function
  change (↑(∑ r ∈ range (D+1), differences w p f r * ((1+X:ℤ[X])^n).coeff r) : ZMod (2^p)) = _
  simp only [Int.cast_sum,Int.cast_mul,coeff_one_add_X_pow,Int.cast_natCast]
  change (∑ r ∈ range (D+1), term r) = _
  rw [all]
  by_cases small : D ≤ n
  · apply sum_subset (range_subset_range.mpr (by omega))
    intro r _ hr
    have high : cutoff w p < r := by change D < r; simpa using hr
    simp [term,tail w p hp f r high]
  · symm
    apply sum_subset (range_subset_range.mpr (by omega))
    intro r _ hr
    have high : n < r := by simpa using hr
    simp [term,Nat.choose_eq_zero_of_lt high]

def rep (w : ℕ) (v : ℤ) : Fin (2^(w+1)) := ⟨(v : ZMod (2^(w+1))).val, ZMod.val_lt _⟩

theorem residue (w : ℕ) (v : ℤ) : ((rep w v).val : ZMod (2^(w+1))) = (v : ZMod (2^(w+1))) :=
  ZMod.natCast_zmod_val _

variable {s : ℕ} {X Y : Type} (w p : ℕ) (f : ZMod (2^(w+1)) → ZMod (2^p))
  (a : X→Fin s→ℤ) (b : Y→Fin s→ℤ)

abbrev Index (s w p : ℕ) := choices s (2^(w+1)) (cutoff w p)

def sender (i : Index s w p) (x : X) := row (fun j => rep w (a x j)) i.val

noncomputable def receiver (i : Index s w p) (y : Y) := function (cutoff w p) (differences w p f)
  (response (fun j => rep w (b y j)) i.val)

theorem separated (hp : 0 < p) (x : X) (y : Y) :
    (((∑ i : Index s w p, sender w p a i x * receiver w p f b i y) : ℤ) : ZMod (2^p)) =
      f (∑ i, (a x i : ZMod (2^(w+1))) * (b y i : ZMod (2^(w+1)))) := by
  let l (j : Fin s) := rep w (a x j)
  let r (j : Fin s) := rep w (b y j)
  have e := truncation (cutoff w p) (differences w p f) l r
  change (↑(∑ i : Index s w p, row l i.val * function (cutoff w p) (differences w p f) (response r i.val)) : ZMod (2^p)) = _
  rw [←e,newton w p hp]
  apply congrArg f
  simp only [Nat.cast_sum,Nat.cast_mul,l,r,residue]

theorem size (s w p : ℕ) : Fintype.card (Index s w p) ≤ (s+cutoff w p).choose (cutoff w p) := by
  simpa only [Fintype.card_coe] using cardinal s (2^(w+1)) (cutoff w p)

theorem zero_width (p : ℕ) (f : ZMod 1 → ZMod (2^p)) (x : ZMod 1) : f x = f 0 :=
  congrArg f (Subsingleton.elim ..)

#print axioms newton
#print axioms separated
#print axioms size
#print axioms zero_width

end Paper7.PermissionModularWord
