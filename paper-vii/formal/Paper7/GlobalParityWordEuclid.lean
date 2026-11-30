import Paper7.GlobalParityModularFrobenius

/-! Fixed-width binary Euclid. A descending scan locates each highest one and an
aligned coefficient XOR cancels it. The decision code never constructs a
polynomial and never asks an oracle for its degree, gcd, or irreducibility. -/
namespace Paper7.GlobalParityWordEuclid
open Polynomial GlobalParityPolynomialEuclid GlobalParityModularFrobenius
open NormalBarrier.BinaryModulus NormalBarrier.QuotientRecovery.BinaryBasis
abbrev F := ZMod 2

def height : (k : ℕ) → (Fin k → F) → ℕ
  | 0, _ => 0
  | k+1, f => if f (Fin.last k)=0 then height k (fun i => f i.castSucc) else k+1

theorem height_exact (p : Polynomial F) (k : ℕ) (f : Fin k → F)
    (low : ∀ i, f i = p.coeff i.val) (high : ∀ i, k ≤ i → p.coeff i=0) :
    height k f = size p := by
  classical
  induction k with
  | zero =>
    have hz : p=0 := by ext i; simpa using high i (Nat.zero_le _)
    simp [hz, height, size]
  | succ k ih =>
    by_cases z : f (Fin.last k)=0
    · rw [height, if_pos z]
      apply ih _ (fun i => low i.castSucc)
      intro i bound
      rcases Nat.eq_or_lt_of_le bound with eq|lt
      · subst i; exact (low (Fin.last k)).symm.trans z
      · exact high i lt
    · rw [height, if_neg z]
      have nz : p.coeff k ≠ 0 := by simpa only [low, Fin.val_last] using z
      have pne : p ≠ 0 := fun h => nz (by simp [h])
      have hd : p.natDegree=k := (natDegree_le_iff_coeff_eq_zero.mpr high).antisymm (le_natDegree_of_ne_zero nz)
      rw [size, if_neg pne, hd]

def rowHeight (r : Row k) : ℕ := height k (entry r)

theorem rowHeight_exact (r : Row k) : rowHeight r=size (polyWord r) :=
  height_exact _ _ _ (fun i => (fromFn_coeff_low _ i.isLt).symm) (fun _ hh => fromFn_coeff_high _ hh)

def shifted (r : Row k) (d : ℕ) : Row k := packed (fun i =>
  if h : d ≤ i.val then entry r ⟨i.val-d, by omega⟩ else 0)

theorem shifted_exact (r : Row k) (d : ℕ) (nz : polyWord r ≠ 0)
    (bound : size (polyWord r)+d ≤ k) : polyWord (shifted r d) = polyWord r * X^d := by
  classical
  rw [size, if_neg nz] at bound
  ext i
  rw [coeff_mul_X_pow']
  by_cases inner : i<k
  · rw [polyWord, fromFn_coeff_low _ inner, shifted, entry_packed]
    by_cases h : d ≤ i
    · rw [dif_pos h, if_pos h, polyWord, fromFn_coeff_low _ (by omega)]
    · rw [dif_neg h, if_neg h]
  · rw [polyWord, fromFn_coeff_high _ (by omega)]
    by_cases h : d ≤ i
    · rw [if_pos h, coeff_eq_zero_of_natDegree_lt (by omega)]
    · rw [if_neg h]

def xorShift (a b : Row k) (d : ℕ) := addRow a (shifted b d)

theorem xorShift_exact (a b : Row k) (an : polyWord a≠0) (bn : polyWord b≠0)
    (le : (polyWord b).natDegree ≤ (polyWord a).natDegree) :
    polyWord (xorShift a b (rowHeight a-rowHeight b)) = cancel (polyWord a) (polyWord b) := by
  classical
  have room := residue_size a
  rw [size, if_neg an] at room
  rw [rowHeight_exact, rowHeight_exact, size, if_neg an, size, if_neg bn]
  rw [Nat.add_sub_add_right, xorShift, poly_add, shifted_exact _ _ bn, cancel, CharTwo.sub_eq_add]
  rw [size, if_neg bn]; omega

def round (s : Row k × Row k) : Row k × Row k :=
  let a := rowHeight s.1
  let b := rowHeight s.2
  if a=0 ∨ b=0 then s
  else if b≤a then (xorShift s.1 s.2 (a-b),s.2) else (s.1,xorShift s.2 s.1 (b-a))

noncomputable def readPair (s : Row k × Row k) := (polyWord s.1, polyWord s.2)

theorem zero_height (r : Row k) : rowHeight r=0 ↔ polyWord r=0 := by
  classical
  rw [rowHeight_exact, size]
  split <;> simp_all

theorem round_exact (s : Row k × Row k) : readPair (round s) = step (readPair s) := by
  classical
  by_cases a : polyWord s.1=0
  · have az := (zero_height s.1).mpr a
    simp [round, az, step, active, readPair, a]
  by_cases b : polyWord s.2=0
  · have bz := (zero_height s.2).mpr b
    simp [round, bz, step, active, readPair, b]
  have az := mt (zero_height s.1).mp a
  have bz := mt (zero_height s.2).mp b
  have live : active (readPair s) := ⟨a,b⟩
  have order : rowHeight s.2≤rowHeight s.1 ↔ (polyWord s.2).natDegree≤(polyWord s.1).natDegree := by
    simp only [rowHeight_exact, size, if_neg a, if_neg b, Nat.add_le_add_iff_right]
  by_cases d : rowHeight s.2≤rowHeight s.1
  · rw [round, if_neg (by simp [az,bz]), if_pos d, step, if_pos live, if_pos (show (readPair s).2.natDegree≤(readPair s).1.natDegree from order.mp d)]
    exact Prod.ext (xorShift_exact _ _ a b (order.mp d)) rfl
  · rw [round, if_neg (by simp [az,bz]), if_neg d, step, if_pos live, if_neg (show ¬(readPair s).2.natDegree≤(readPair s).1.natDegree from mt order.mpr d)]
    exact Prod.ext rfl (xorShift_exact _ _ b a (Nat.le_of_not_ge (mt order.mpr d)))

def rounds (s : Row k × Row k) : ℕ → Row k × Row k
  | 0 => s
  | j+1 => round (rounds s j)

theorem rounds_exact (s : Row k × Row k) (j : ℕ) : readPair (rounds s j) = run (readPair s) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [rounds, round_exact, ih, run]

theorem one_height (r : Row k) : rowHeight r=1 ↔ polyWord r=1 := by
  classical
  rw [rowHeight_exact]
  by_cases z : polyWord r=0
  · simp [size,z]
  · rw [size,if_neg z,Nat.add_right_cancel_iff]
    constructor
    · intro h
      have h1 := (monic z).coeff_natDegree
      rw [h] at h1
      rw [eq_C_of_natDegree_eq_zero h, h1, C_1]
    · intro h; simp [h]

#print axioms rounds_exact
end Paper7.GlobalParityWordEuclid
