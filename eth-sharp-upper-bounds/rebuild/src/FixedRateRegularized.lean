import Paper7.CircuitBlocksSparseCSPRate

noncomputable section
namespace SharpETH.Fixed

/-- Exact all-n conversion from CP74's fixed-arity rate to the regularized
statement scale, keeping the arity factor explicit. -/
theorem rate_regularized (n k : ℕ) :
    Paper7.CircuitBlocks.SparseCSP.rate n (max 1 (k : ℝ)) ≤
      Real.sqrt (1+Real.logb 2 (8*max 1 (k : ℝ))) *
        ((n : ℝ)/Real.sqrt (Real.logb 2 ((n : ℝ)+16))) := by
  let b := max 1 (k : ℝ)
  let x := (n : ℝ)
  let u := 2+x/b
  let q := 8*b
  have b1 : 1 ≤ b := le_max_left _ _
  have bp : 0 < b := by linarith
  have x0 : 0 ≤ x := Nat.cast_nonneg _
  have db : 0 ≤ x/b := div_nonneg x0 bp.le
  have u2 : 2 ≤ u := by dsimp [u]; linarith
  have up : 0 < u := by linarith
  have qp : 0 < q := by dsimp [q]; positivity
  have hu : x+16 ≤ q*u := by
    dsimp [q,u]
    have f : b*(x/b)=x := mul_div_cancel₀ x bp.ne'
    nlinarith only [f,b1,x0]
  have lu : 1 ≤ Real.logb 2 u := by
    calc
      1 = Real.logb 2 2 := by simp
      _ ≤ Real.logb 2 u := Real.logb_le_logb_of_le (by norm_num) (by norm_num) u2
  have lq : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by dsimp [q]; linarith)
  have fac : Real.logb 2 (x+16) ≤ (1+Real.logb 2 q)*Real.logb 2 u := by
    calc
      _ ≤ Real.logb 2 (q*u) := Real.logb_le_logb_of_le (by norm_num) (by linarith) hu
      _ = Real.logb 2 q + Real.logb 2 u := Real.logb_mul qp.ne' up.ne'
      _ ≤ _ := by nlinarith only [mul_nonneg lq (sub_nonneg.mpr lu)]
  have h := Real.sqrt_le_sqrt fac
  rw [Real.sqrt_mul (show 0 ≤ 1+Real.logb 2 q by linarith)] at h
  have p1 : 0 < Real.sqrt (Real.logb 2 u) := Real.sqrt_pos.mpr (by linarith)
  have p2 : 0 < Real.sqrt (Real.logb 2 (x+16)) :=
    Real.sqrt_pos.mpr (Real.logb_pos (by norm_num) (by linarith))
  change x/Real.sqrt (Real.logb 2 u) ≤ Real.sqrt (1+Real.logb 2 q)*(x/Real.sqrt (Real.logb 2 (x+16)))
  rw [← mul_div_assoc, div_le_div_iff₀ p1 p2]
  calc
    _ ≤ x*(Real.sqrt (1+Real.logb 2 q)*Real.sqrt (Real.logb 2 u)) := mul_le_mul_of_nonneg_left h x0
    _ = _ := by ring

#print axioms rate_regularized
end SharpETH.Fixed
