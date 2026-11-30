import Paper7.ReductionSubexponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Paper7.ReductionCalls
open Filter Asymptotics

theorem log_length_small : (fun N : ℕ=>Real.log ((N:ℝ)+1)) =o[atTop] (fun N=>(N:ℝ)) := by
  have shifted:Tendsto (fun N : ℕ=>(N:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h:=Real.isLittleO_log_id_atTop.comp_tendsto shifted
  apply h.trans_isBigO
  apply IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop 1] with N hN
  have one:1≤(N:ℝ):=by exact_mod_cast hN
  have nn:0≤(N:ℝ):=Nat.cast_nonneg N
  simp only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg nn,
    abs_of_nonneg (by linarith : 0≤(N:ℝ)+1)]
  linarith

theorem constant_small (C : ℝ) : (fun _ : ℕ=>C) =o[atTop] (fun N=>(N:ℝ)) := by
  simpa only [Function.comp_apply,id_eq] using
    (isLittleO_const_id_atTop C).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem priced_log (C : ℝ) (a N t : ℕ) (rate : ℝ) (Cpos : 1≤C) (nonneg : 0≤rate)
    (bound : (t:ℝ)≤C*((N:ℝ)+1)^a*(2:ℝ)^rate) :
    Real.log ((t:ℝ)+1)≤Real.log 2+Real.log C+(a:ℝ)*Real.log ((N:ℝ)+1)+rate*Real.log 2 := by
  have cp:0<C:=by linarith
  have np:0<(N:ℝ)+1:=by positivity
  have powN:1≤((N:ℝ)+1)^a:=one_le_pow₀ (by have n:0≤(N:ℝ):=Nat.cast_nonneg N;linarith)
  have powR:1≤(2:ℝ)^rate:=Real.one_le_rpow (by norm_num) nonneg
  have first:1≤C*((N:ℝ)+1)^a:=by nlinarith [mul_le_mul_of_nonneg_left powN cp.le]
  have whole:1≤C*((N:ℝ)+1)^a*(2:ℝ)^rate:=by
    have h:=mul_le_mul_of_nonneg_left powR (show 0≤C*((N:ℝ)+1)^a by positivity)
    nlinarith
  have enlarged:(t:ℝ)+1≤2*(C*((N:ℝ)+1)^a*(2:ℝ)^rate):=by linarith
  have h:=Real.log_le_log (by positivity) enlarged
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (ne_of_gt cp) (by positivity),
    Real.log_pow,Real.log_rpow (by norm_num : (0:ℝ)<2)] at h
  linarith

theorem polynomial_exponential {rate : ℕ→ℝ} {cost : ℕ→ℕ}
    (small : rate =o[atTop] (fun N=>(N:ℝ))) (C : ℝ) (a : ℕ) (Cpos : 1≤C)
    (nonneg : ∀ᶠN in atTop,0≤rate N)
    (bound : ∀ᶠN in atTop,(cost N:ℝ)≤C*((N:ℝ)+1)^a*(2:ℝ)^(rate N)) :
    Subexponential cost := by
  apply (smallLog_iff_subexponential cost).mp
  have total:=((constant_small (Real.log 2+Real.log C)).add
    (log_length_small.const_mul_left (a:ℝ))).add (small.const_mul_left (Real.log 2))
  apply IsBigO.trans_isLittleO (g:=fun N : ℕ=>
    (Real.log 2+Real.log C+(a:ℝ)*Real.log ((N:ℝ)+1))+Real.log 2*rate N) ?_ total
  apply IsBigO.of_bound 1
  filter_upwards [nonneg,bound] with N positive finite
  have low:0≤Real.log ((cost N:ℝ)+1):=Real.log_nonneg (by
    have h:0≤(cost N:ℝ):=Nat.cast_nonneg _;linarith)
  have upper:=priced_log C a N (cost N) (rate N) Cpos positive finite
  have high:0≤Real.log 2+Real.log C+(a:ℝ)*Real.log ((N:ℝ)+1)+Real.log 2*rate N:=by nlinarith
  simp only [Real.norm_eq_abs,abs_of_nonneg low,abs_of_nonneg high,one_mul]
  nlinarith

#print axioms priced_log
#print axioms polynomial_exponential
end Paper7.ReductionCalls
