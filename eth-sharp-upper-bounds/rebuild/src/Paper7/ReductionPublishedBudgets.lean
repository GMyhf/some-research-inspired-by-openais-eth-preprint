import Paper7.ReductionLogComparison
import Paper7.ReductionPolynomialOverhead

noncomputable section
namespace Paper7.ReductionSavings
open Filter Asymptotics
open scoped Topology

def allowance (b N : ℕ) : ℝ := (N:ℝ)/weight b N

theorem allowance_value (b N : ℕ) :
    allowance b N=(N:ℝ)*Real.sqrt (Real.log N)/|Real.log (Real.log N)|^b := by
  simp only [allowance,weight,div_div_eq_mul_div]

theorem weight_pos (b : ℕ) {N : ℝ} (large : 2≤Real.log N) : 0<weight b N := by
  unfold weight
  exact div_pos (pow_pos (abs_pos.mpr (ne_of_gt (Real.log_pos (by linarith)))) _)
    (Real.sqrt_pos.mpr (by linarith))

theorem sqrt_small : (fun N : ℕ=>Real.sqrt (N:ℝ)) =o[atTop] (fun N=>(N:ℝ)) := by
  apply IsLittleO.of_bound
  intro ε positive
  filter_upwards [eventually_ge_atTop ⌈1/ε^2⌉₊] with N hN
  have threshold:1/ε^2≤(N:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast hN)
  have enough:1≤(N:ℝ)*ε^2:=(div_le_iff₀ (sq_pos_of_pos positive)).mp threshold
  have multiplied:=mul_le_mul_of_nonneg_left enough (show 0≤(N:ℝ) from Nat.cast_nonneg N)
  have small:Real.sqrt (N:ℝ)≤ε*N:=Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show 0≤(N:ℝ) from Nat.cast_nonneg N)] using small

theorem weighted_small (b : ℕ) (v : ℕ→ℕ)
    (size : (fun N=>(v N:ℝ)) =o[atTop] (allowance b)) :
    (fun N=>(v N:ℝ)*weight b N) =o[atTop] (fun N=>(N:ℝ)) := by
  have h:=size.mul_isBigO (isBigO_refl (fun N : ℕ=>weight b N) atTop)
  have large : ∀ᶠN : ℕ in atTop,2≤Real.log N:=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  refine h.congr' (Eventually.of_forall (fun _=>rfl)) ?_
  filter_upwards [large] with N hN
  exact div_mul_cancel₀ _ (ne_of_gt (weight_pos b hN))

theorem original_length (b k : ℕ) (v : ℕ→ℕ)
    (polynomial : ∀ᶠN in atTop,v N≤N^k)
    (size : (fun N=>(v N:ℝ)) =o[atTop] (allowance b)) :
    (fun N=>exponent b (v N)) =o[atTop] (fun N=>(N:ℝ)) := by
  obtain ⟨C,Cone,linear⟩:=exponent_linear b
  let D:ℝ:=2^(b+1)
  have h:= (sqrt_small.const_mul_left C).add ((weighted_small b v size).const_mul_left D)
  have large : ∀ᶠN : ℕ in atTop,max 2 ((k:ℝ)+1)≤Real.log N:=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  apply IsBigO.trans_isLittleO (g:=fun N : ℕ=>C*Real.sqrt (N:ℝ)+D*((v N:ℝ)*weight b N)) ?_ h
  apply IsBigO.of_bound 1
  filter_upwards [polynomial,large,eventually_ge_atTop 2] with N hpoly hlog hN
  have cp:0≤C:=by linarith
  have dp:0≤D:=by dsimp [D];positivity
  have sn:0≤C*Real.sqrt (N:ℝ):=mul_nonneg cp (Real.sqrt_nonneg _)
  have en:0≤D*((v N:ℝ)*weight b N):=mul_nonneg dp (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _))
  have own:0≤exponent b (v N):=mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg own,abs_of_nonneg (add_nonneg sn en),one_mul]
  by_cases small:(v N:ℝ)≤Real.sqrt (N:ℝ)
  · exact (linear (v N)).trans ((mul_le_mul_of_nonneg_left small cp).trans (le_add_of_nonneg_right en))
  · have ratio:=original_size_comparison b k N (v N) hN hlog (lt_of_not_ge small) hpoly
    have upper:=mul_le_mul_of_nonneg_left ratio (show 0≤(v N:ℝ) from Nat.cast_nonneg _)
    have same:(v N:ℝ)*(2^(b+1)*weight b N)=D*((v N:ℝ)*weight b N):=by dsimp [D];ring
    rw [same] at upper
    exact upper.trans (le_add_of_nonneg_left sn)

#print axioms allowance_value
#print axioms weighted_small
#print axioms original_length

theorem published_time (b k a : ℕ) (v time : ℕ→ℕ) (C A : ℝ) (cp : 1≤C) (ap : 0≤A)
    (polynomial : ∀ᶠN in atTop,v N≤N^k)
    (size : (fun N=>(v N:ℝ)) =o[atTop] (allowance b))
    (bound : ∀ᶠN in atTop,(time N:ℝ)≤C*((N:ℝ)+1)^a*(2:ℝ)^(A*exponent b (v N))) :
    ReductionCalls.Subexponential time := by
  apply ReductionCalls.polynomial_exponential ((original_length b k v polynomial size).const_mul_left A) C a cp ?_ bound
  exact Eventually.of_forall (fun N=>mul_nonneg ap (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _)))

#print axioms published_time
end Paper7.ReductionSavings
