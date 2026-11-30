import Paper7.ReductionPowerBudgets

/-! Transfer the source packet width constraint to the actual explicit
binary-grid input length. Arbitrary fixed constants in the exponent
are absorbed. -/
namespace Paper7.DenseRootPacketStream
open Filter Asymptotics

theorem cubic_eventually (s : ℕ → ℕ) (C : ℕ) (size_ : ∀ᶠ w in atTop, s w ≤ C*(w+1)^2) :
    ∀ᶠ w in atTop, s w ≤ w^3 := by
  filter_upwards [size_,eventually_ge_atTop (4*C+1)] with w size bound
  have twice : w+1 ≤ 2*w := by omega
  calc s w ≤ C*(w+1)^2 := size
       _ ≤ C*(2*w)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left twice _)
       _ = (4*C)*w^2 := by ring
       _ ≤ w*w^2 := Nat.mul_le_mul_right _ (by omega)
       _ = w^3 := by ring

set_option exponentiation.threshold 1024 in
theorem exponent_small (s L : ℕ → ℕ) (C : ℕ) (positive : ∀ᶠ w in atTop, 0 < s w)
    (size_ : ∀ᶠ w in atTop, s w ≤ C*(w+1)^2)
    (packet : ∀ᶠ w in atTop, L w ^ 1000 ≤ s w) :
    (fun w => (L w : ℝ) * Real.log (s w)) =o[atTop] (fun w : ℕ => (w : ℝ)) := by
  have cubic := cubic_eventually s C size_
  let g := fun w : ℕ => Real.sqrt w
  have width : (fun w => (L w : ℝ)) =O[atTop] g := by
    apply IsBigO.of_bound 1
    filter_upwards [cubic,packet] with w size pk
    have sixth : (L w)^6 ≤ (L w)^1000 := by
      by_cases h : L w = 0
      · rw [h,zero_pow (by decide : (6:ℕ) ≠ 0),zero_pow (by decide : (1000:ℕ) ≠ 0)]
      · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide)
    have sq : (L w)^2 ≤ w := by
      apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
      rw [← pow_mul]; exact sixth.trans (pk.trans size)
    have realSq : (L w : ℝ)^2 ≤ (w : ℝ) := by exact_mod_cast sq
    simp only [g, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (L w) : (0:ℝ) ≤ L w), abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
    exact (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr realSq
  have log_ : (fun w => Real.log (s w)) =o[atTop] g := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
    have upper : (fun w : ℕ => 3 * Real.log (w:ℝ)) =o[atTop] g := by
      apply (h.const_mul_left (3:ℝ)).congr_right
      intro w; exact (Real.sqrt_eq_rpow _).symm
    apply ReductionLanguages.nonnegative_part upper
    · exact positive.mono (fun w pos => Real.log_nonneg (by exact_mod_cast pos))
    · filter_upwards [positive,cubic] with w p bw
      have e := Real.log_le_log (show 0 < (s w : ℝ) by exact_mod_cast p) (show (s w : ℝ) ≤ (w : ℝ)^3 by exact_mod_cast bw)
      simpa only [Real.log_pow,Nat.cast_ofNat] using e
  apply (width.mul_isLittleO log_).congr_right
  intro w
  exact Real.mul_self_sqrt (Nat.cast_nonneg _)

theorem explicit_absorption (s L length_ : ℕ → ℕ) (C : ℕ) (c : ℝ) (positive : ∀ᶠ w in atTop, 0 < s w)
    (size_ : ∀ᶠ w in atTop, s w ≤ C*(w+1)^2) (packet : ∀ᶠ w in atTop, L w^1000 ≤ s w)
    (explicit : ∀ᶠ w in atTop, 2^(2*w) ≤ length_ w) :
    ∀ᶠ w in atTop, Real.exp (c*((L w : ℝ)*Real.log (s w))) ≤ (length_ w : ℝ) := by
  have lim := (exponent_small s L C positive size_ packet).const_mul_left c
  have hl : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  filter_upwards [lim.bound hl,explicit] with w cost len
  have fit : c*((L w : ℝ)*Real.log (s w)) ≤ (2 * Real.log 2)*(w:ℝ) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg w : (0:ℝ) ≤ w)] at cost
    exact (le_abs_self _).trans cost
  have result : Real.exp (c*((L w : ℝ)*Real.log (s w))) ≤ (2 : ℝ)^(2*w) := by
    apply (Real.log_le_log_iff (Real.exp_pos _) (pow_pos (by norm_num) _)).mp
    rw [Real.log_exp,Real.log_pow]
    push_cast
    linarith
  exact result.trans (by exact_mod_cast len)

end Paper7.DenseRootPacketStream
#print axioms Paper7.DenseRootPacketStream.exponent_small
#print axioms Paper7.DenseRootPacketStream.explicit_absorption
