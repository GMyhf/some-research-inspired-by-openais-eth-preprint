import Paper7.AtomicProcessingLayout

/-! The public Fermat constants in the chart printer have polynomial
bit length at the chosen logarithmic scale. Iterating exact signed integers
to generate these constants does not hide exponentially large coefficient data. -/
namespace Paper7.AtomicProcessing
open NativeComplexity

theorem delta_magnitude (z : ℤ) : (delta z).natAbs+1 ≤ (z.natAbs+1)^2 := by
  have eq := congrArg Int.natAbs (two_mul_delta z)
  have ht := Int.natAbs_add_le z (-(z^2))
  rw [←sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_pow] at ht
  rw [Int.natAbs_mul] at eq
  change 2*(delta z).natAbs=(z-z^2).natAbs at eq
  have h : (delta z).natAbs≤z.natAbs+z.natAbs^2 := by omega
  nlinarith only [h,Nat.zero_le z.natAbs]

theorem iter_magnitude (z : ℤ) (j : ℕ) :
    (deltaIter z j).natAbs+1≤(z.natAbs+1)^(2^j) := by
  induction j with
  | zero => simp [deltaIter]
  | succ j ih =>
    rw [deltaIter,pow_succ, pow_mul]
    exact (delta_magnitude _).trans (Nat.pow_le_pow_left ih _)

def constants (z : ℤ) : ℕ → List ℤ
  | 0 => [z]
  | j+1 => z::constants (delta z) j

theorem constants_get (z : ℤ) (s : ℕ) (j : ℕ) (hj : j≤s) :
    (constants z s)[j]?=some (deltaIter z j) := by
  have commute (v : ℤ) (m : ℕ) : deltaIter (delta v) m=deltaIter v (m+1) := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg delta ih
  induction s generalizing z j with
  | zero =>
    have e : j=0 := by omega
    simp [e,constants,deltaIter]
  | succ s ih =>
    cases j with
    | zero => rfl
    | succ j => rw [constants,List.getElem?_cons_succ,ih _ _ (by omega),commute]

theorem chart_constant (s : ℕ) (r : Fin (2^s)) (j : ℕ) (hj : j≤s) :
    (deltaIter (r.val:ℤ) j).natAbs+1≤2^(s*2^s) := by
  apply (iter_magnitude ..).trans
  rw [pow_mul]
  have hb : (r.val:ℤ).natAbs+1≤2^s := r.isLt
  exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide : 0<2) hj))

theorem constant_bits (w : ℕ) (hw : 0<w) (s : ℕ) (hs : s∈layout w)
    (r : Fin (2^s)) (j : ℕ) (hj : j≤s) :
    (deltaIter (r.val:ℤ) j).natAbs+1≤2^((w+1)^2) := by
  have h2 := (Nat.pow_le_pow_right (by decide : 0<2) (layout_small w hs)).trans (chunk_power w hw)
  have h1 : s≤w+1 := Nat.lt_two_pow_self.le.trans h2
  exact (chart_constant s r j hj).trans (Nat.pow_le_pow_right (by decide) (by
    rw [sq]; exact Nat.mul_le_mul h1 h2))

def coordinates (s : ℕ) : List (List ℤ) := (List.finRange (2^s)).map (fun r=>constants (r.val:ℤ) s)

theorem prepared (s : ℕ) (r : Fin (2^s)) (j : ℕ) (hj : j≤s) :
    (((coordinates s)[r.val]?).bind (fun row => row[j]?))=some (deltaIter (r.val:ℤ) j) := by
  have row : (List.finRange (2^s))[r.val]?=some r := by
    rw [List.getElem?_eq_getElem (by simpa only [List.length_finRange] using r.isLt)]
    rw [List.getElem_finRange]
    exact congrArg some (Fin.ext rfl)
  simp only [coordinates,List.getElem?_map,row,Option.map_some,Option.bind_some]
  exact constants_get _ _ _ hj

theorem constants_length (z : ℤ) (s : ℕ) : (constants z s).length=s+1 := by
  induction s generalizing z with
  | zero => rfl
  | succ s ih => simp [constants,ih]

theorem preprocessing_steps (s : ℕ) :
    ((coordinates s).map List.length).sum=(2^s)*(s+1) := by
  simp [coordinates,List.map_map,Function.comp_def,constants_length]

end Paper7.AtomicProcessing
