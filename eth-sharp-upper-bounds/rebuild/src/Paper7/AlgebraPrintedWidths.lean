import Paper7.AlgebraTwoSchedule
import Paper7.AlgebraPrintedCopies
import Paper7.MainSparseOptimization

/-! On the printed permission family, the occupied physical cells themselves
bound both route widths. The simultaneous rounding threshold is then eventual,
uniformly over the two layouts. -/

namespace Paper7.PrintedWidths

open Filter PhysicalCells SourceUnions HeavyWords TwoSchedule
open scoped Classical Topology

theorem positive_copies (N : ℕ) : 0 < printedK N := by
  apply Nat.ceil_pos.mpr
  have h : 1 < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < N + 2 by omega)
  exact sq_pos_of_pos (Real.logb_pos (by norm_num : 1 < (2 : ℝ)) h)

theorem copies_upper (N : ℕ) : printedK N ≤ (N + 2) ^ 2 := by
  let x := Real.logb 2 ((N + 2 : ℕ) : ℝ)
  have x0 : 0 ≤ x := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N + 2 by omega))
  have c : ⌈x⌉₊ = Nat.clog 2 (N + 2) := Real.natCeil_logb_natCast 2 (N + 2)
  have lc : Nat.clog 2 (N + 2) ≤ N + 2 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self.le)
  have xh : x ≤ ((N + 2 : ℕ) : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast c.le.trans lc)
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow]
  exact (sq_le_sq₀ x0 (Nat.cast_nonneg _)).mpr xh

theorem population_upper {N : ℕ} (large : 2 ≤ N) : P (N := N) (K := printedK N) ≤ 4 * N ^ 4 := by
  rw [pin_dimension, edge_dimension]
  calc
    _ ≤ (N * N) * (2 * N) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..))
      ((copies_upper N).trans (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

theorem occupied_width {E A : Type} [Fintype E] [Nonempty E] [Fintype A] [DecidableEq A]
    {u M : ℕ} (labels : 2 ≤ Fintype.card A) (cell : E → Word u A × Word u A)
    (load : ∀ w z, (Fintype.card A ^ (u + 1)) ^ 2 * size cell (w, z) ≤ 2 * M) :
    2 ^ (u + 1) ≤ 2 * M := by
  let p := Classical.arbitrary E
  have occurs : 0 < size cell (cell p) := Fintype.card_pos_iff.mpr ⟨p, rfl⟩
  calc
    _ ≤ Fintype.card A ^ (u + 1) := Nat.pow_le_pow_left labels _
    _ ≤ (Fintype.card A ^ (u + 1)) ^ 2 := Nat.le_self_pow (by decide) _
    _ ≤ (Fintype.card A ^ (u + 1)) ^ 2 * size cell (cell p) := Nat.le_mul_of_pos_right _ occurs
    _ ≤ _ := load _ _

theorem log_width {N w : ℕ} (large : 2 ≤ N) (mass : 2 ^ w ≤ 38 * P (N := N) (K := printedK N)) :
    w ≤ 8 + 4 * Nat.clog 2 N := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  let L := Nat.clog 2 N
  calc
    _ ≤ 38 * P (N := N) (K := printedK N) := mass
    _ ≤ 38 * (4 * N ^ 4) := Nat.mul_le_mul_left _ (population_upper large)
    _ = 152 * N ^ 4 := by ring
    _ ≤ 2 ^ 8 * (2 ^ L) ^ 4 := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) N) 4)
    _ = _ := by rw [← pow_mul, pow_add]; congr 2; omega

theorem eventual : ∀ᶠ N : ℕ in atTop,
    200000 ≤ Nat.clog 2 N ∧ 12 ≤ N ∧ ∀ q, q ≤ 16 + 8 * Nat.clog 2 N → threshold q ≤ N / 6 := by
  filter_upwards [MainSparse.clog_atTop.eventually (eventually_ge_atTop 200000),
    eventually_ge_atTop 12, MainSparse.clog_power_eventually (6 * (528 * 640000 ^ 2) * 24 ^ 2) 2]
    with N logN twelve growth
  refine ⟨logN, twelve, fun q hq => (Nat.le_div_iff_mul_le (by decide)).mpr ?_⟩
  have bound : q ≤ 24 * Nat.clog 2 N := by omega
  calc
    _ = (6 * (528 * 640000 ^ 2)) * q ^ 2 := by unfold threshold; ring
    _ ≤ (6 * (528 * 640000 ^ 2)) * (24 * Nat.clog 2 N) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = (6 * (528 * 640000 ^ 2) * 24 ^ 2) * (Nat.clog 2 N) ^ 2 := by ring
    _ ≤ N := growth

#print axioms copies_upper
#print axioms occupied_width
#print axioms log_width
#print axioms eventual

end Paper7.PrintedWidths
