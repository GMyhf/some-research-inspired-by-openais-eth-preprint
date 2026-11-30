import Paper7.ReductionLogSavings

namespace Paper7.ReductionSavings

theorem weight_comparison (b : ℕ) (N v k : ℝ)
    (large : 2≤Real.log N) (positive : 0<k) (room : Real.log k≤Real.log (Real.log N))
    (lower : Real.log N≤2*Real.log v) (upper : Real.log v≤k*Real.log N) :
    weight b v≤(2:ℝ)^(b+1)*weight b N := by
  have logN:0<Real.log N:=by linarith
  have logV:1≤Real.log v:=by linarith
  have logVp:0<Real.log v:=by linarith
  have lN:0≤Real.log (Real.log N):=Real.log_nonneg (by linarith)
  have lV:0≤Real.log (Real.log v):=Real.log_nonneg logV
  have high:Real.log (Real.log v)≤2*Real.log (Real.log N):=by
    have h:=Real.log_le_log logVp upper
    rw [Real.log_mul (ne_of_gt positive) (ne_of_gt logN)] at h
    linarith
  have numerator:|Real.log (Real.log v)|^b≤2^b*|Real.log (Real.log N)|^b:=by
    rw [abs_of_nonneg lV,abs_of_nonneg lN,←mul_pow]
    exact pow_le_pow_left₀ lV high b
  have sqrtV:0<Real.sqrt (Real.log v):=Real.sqrt_pos.mpr logVp
  have sqrtN:0<Real.sqrt (Real.log N):=Real.sqrt_pos.mpr logN
  have den:Real.sqrt (Real.log N)≤2*Real.sqrt (Real.log v):=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h:=Real.sq_sqrt logVp.le
    nlinarith
  unfold weight
  rw [←mul_div_assoc,div_le_div_iff₀ sqrtV sqrtN]
  calc
    |Real.log (Real.log v)|^b*Real.sqrt (Real.log N)
      ≤(2^b*|Real.log (Real.log N)|^b)*Real.sqrt (Real.log N):=
        mul_le_mul_of_nonneg_right numerator sqrtN.le
    _≤(2^b*|Real.log (Real.log N)|^b)*(2*Real.sqrt (Real.log v)):=
        mul_le_mul_of_nonneg_left den (by positivity)
    _=2^(b+1)*|Real.log (Real.log N)|^b*Real.sqrt (Real.log v):=by rw [pow_succ];ring

theorem original_size_comparison (b k N v : ℕ)
    (largeN : 2≤N) (logN : max 2 ((k:ℝ)+1)≤Real.log N)
    (small : Real.sqrt (N:ℝ)<(v:ℝ)) (polynomial : v≤N^k) :
    weight b v≤(2:ℝ)^(b+1)*weight b N := by
  have np:0<(N:ℝ):=by exact_mod_cast (by omega : 0<N)
  have vp:0<(v:ℝ):=(Real.sqrt_pos.mpr np).trans small
  have two:2≤Real.log N:=(le_max_left ..).trans logN
  have kl:(k:ℝ)+1≤Real.log N:=(le_max_right ..).trans logN
  have lower:Real.log N≤2*Real.log v:=by
    have h:=Real.log_le_log (Real.sqrt_pos.mpr np) small.le
    rw [Real.sqrt_eq_rpow,Real.log_rpow np] at h
    linarith
  have upper:Real.log v≤((k:ℝ)+1)*Real.log N:=by
    have h:=Real.log_le_log vp (show (v:ℝ)≤(N:ℝ)^k by exact_mod_cast polynomial)
    rw [Real.log_pow] at h
    nlinarith
  exact weight_comparison b N v ((k:ℝ)+1) two (by positivity)
    (Real.log_le_log (by positivity) kl) lower upper

#print axioms weight_comparison
#print axioms original_size_comparison
end Paper7.ReductionSavings
