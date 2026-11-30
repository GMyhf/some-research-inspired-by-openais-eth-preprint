import Paper7.AlgebraGeometricLogBudget

/-! A numerical trace cap need not be attained. The logarithmic
choice gives an explicit linear bound uniform in the residue size.
For a single trace the one-digit bound follows from the exact law. -/
noncomputable section
namespace Paper7.SmallBall.GeometricBudget
theorem linear {q J:ℕ} (hq:2≤q) (hJ:0<J) (d:ℕ):
    (threshold q d J:ℝ)≤1+2*Real.logb q J+2*d:=by
  have large:1<(q:ℝ):=by exact_mod_cast (show 1<q by omega)
  have two:(2:ℝ)≤q:=by exact_mod_cast hq
  have Jpos:(1:ℝ)≤J:=by exact_mod_cast hJ
  let x:ℝ:=(q:ℝ)^(-(1/2):ℝ)
  have xp:0<x:=Real.rpow_pos_of_pos (zero_lt_one.trans large) _
  have small:x≤1:=Real.rpow_le_one_of_one_le_of_nonpos large.le (by norm_num)
  have l:=Real.logb_le_logb_of_le large (show 0<1+x by linarith) (show 1+x≤q by linarith)
  rw [Real.logb_self_eq_one large] at l
  have a:=Real.logb_nonneg large Jpos;have b:=Real.logb_nonneg large (show 1≤1+x by linarith)
  have nonneg:0≤logAmount q d J:=add_nonneg (by positivity) (mul_nonneg (by positivity) b)
  have bound:=Nat.floor_le nonneg
  rw [threshold,Nat.cast_add,Nat.cast_one]
  change (⌊logAmount q d J⌋₊:ℝ)≤2*Real.logb q J+2*(d:ℝ)*Real.logb q (1+x) at bound
  nlinarith [mul_le_mul_of_nonneg_left l (show 0≤(d:ℝ) by positivity)]

theorem tail_nonneg {q:ℕ} (hq:2≤q) (d t:ℕ):0≤exactTail (q:ℚ)⁻¹ d t:=by
  have q1:(1:ℚ)≤q:=by exact_mod_cast (show 1≤q by omega)
  have down:0≤1-(q:ℚ)⁻¹:=sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr q1)
  unfold exactTail;split
  · norm_num
  · apply Finset.sum_nonneg;intro _ _;positivity

theorem within {q J:ℕ} (hq:2≤q) (hJ:0<J) (d k:ℕ) (limited:k≤J):
    (k:ℚ)*exactTail (q:ℚ)⁻¹ d (threshold q d J)<1:=
  (mul_le_mul_of_nonneg_right (show (k:ℚ)≤J by exact_mod_cast limited) (tail_nonneg hq ..)).trans_lt (budget hq hJ d)

theorem at_one (u:ℚ) (d:ℕ):exactTail u d 1=1-(1-u)^d:=by
  induction d with
  | zero=>simp [exactTail]
  | succ d ih=>
    rw [show 1=0+1 from rfl,exactTail_succ,show exactTail u (d+1) 0=1 by simp [exactTail]]
    change u*1+(1-u)*exactTail u d 1=1-(1-u)^(d+1)
    rw [ih,pow_succ];ring

theorem single {q:ℕ} (hq:2≤q) (d:ℕ):exactTail (q:ℚ)⁻¹ d 1<1:=by
  rw [at_one]
  have q1:1<(q:ℚ):=by exact_mod_cast (show 1<q by omega)
  have u:(q:ℚ)⁻¹<1:=(inv_lt_one₀ (zero_lt_one.trans q1)).mpr q1
  linarith [pow_pos (sub_pos.mpr u) d]
end Paper7.SmallBall.GeometricBudget
#print axioms Paper7.SmallBall.GeometricBudget.linear
#print axioms Paper7.SmallBall.GeometricBudget.within
