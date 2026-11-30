import Paper7.CircuitBlocksSparseCSPRate
import Paper7.ReductionSubexponential

noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Real Filter Asymptotics
open scoped Topology

theorem log_width {w k : ℕ} (hw : 4≤w) (hk : (k:ℝ)≤(w:ℝ)/Real.logb 2 w) :
    rate w (max 1 (k:ℝ)) ≤ (w:ℝ)/Real.sqrt (Real.logb 2 (Real.logb 2 w)) := by
  have ww : (4:ℝ)≤w := by exact_mod_cast hw
  have wp : 0<(w:ℝ) := by linarith
  have two : (2:ℝ)≤Real.logb 2 w := (Real.le_logb_iff_rpow_le (by norm_num) wp).mpr (by norm_num; exact hw)
  have lp : 0<Real.logb 2 w := by linarith
  have cap : Real.logb 2 w≤(w:ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) wp).mpr
    rw [Real.rpow_natCast];exact_mod_cast (Nat.lt_two_pow_self (n:=w)).le
  let b:=max 1 (k:ℝ)
  have low : 1≤b := le_max_left ..
  have bs : b≤w/Real.logb 2 w := max_le ((one_le_div lp).mpr cap) hk
  have scale : Real.logb 2 w≤w/b := (le_div_iff₀ (by linarith)).mpr (by simpa only [mul_comm] using (le_div_iff₀ lp).mp bs)
  have d := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) lp (by linarith : Real.logb 2 w≤2+w/b)
  exact div_le_div_of_nonneg_left wp.le (Real.sqrt_pos.mpr (Real.logb_pos (by norm_num) (by linarith))) (Real.sqrt_le_sqrt d)

theorem sublinear_rate (k : ℕ→ℕ) (width : (fun n=>(k n:ℝ)) =o[atTop] (fun n=>(n:ℝ))) :
    (fun n : ℕ=>rate n (max 1 (k n:ℝ))) =o[atTop] (fun n=>(n:ℝ)) := by
  let b:=fun n : ℕ=>max 1 (k n:ℝ)
  have q : Tendsto (fun n : ℕ=>b n/n) atTop (𝓝 0) := by
    have h:=tendsto_one_div_atTop_nhds_zero_nat.max width.tendsto_div_nhds_zero
    simpa only [max_self,max_div_div_right (Nat.cast_nonneg _),b] using h
  have pos : ∀ᶠ n : ℕ in atTop,0<b n/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact div_pos (lt_of_lt_of_le (by norm_num) (le_max_left ..)) (by exact_mod_cast (Nat.zero_lt_one.trans_le hn))
  have up : Tendsto (fun n : ℕ=>(n:ℝ)/b n) atTop atTop := by
    have h:=tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨q,pos⟩)
    simpa only [Function.comp_def,inv_div] using h
  have lg := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_atTop_add_const_left atTop (2:ℝ) up)
  have large : Tendsto (fun n:ℕ=>Real.sqrt (Real.logb 2 (2+n/b n))) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp lg
  apply (isLittleO_iff_tendsto' (by filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn; intro e;exact (by exact_mod_cast (Nat.zero_lt_one.trans_le hn) : 0<(n:ℝ)).ne' e |>.elim)).mpr
  apply (tendsto_inv_atTop_zero.comp large).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have ne : (n:ℝ)≠0 := (show 0<(n:ℝ) by exact_mod_cast (Nat.zero_lt_one.trans_le hn)).ne'
  change (_ : ℝ)⁻¹=(n:ℝ)/Real.sqrt (Real.logb 2 (2+n/b n))/n
  field_simp [ne]

theorem combined_sublinear (k : ℕ→ℕ) (h : ℕ→ℝ) (C : ℝ)
    (width : (fun n=>(k n:ℝ)) =o[atTop] (fun n=>(n:ℝ)))
    (predicateCost : h =o[atTop] (fun n : ℕ=>(n:ℝ))) :
    (fun n : ℕ=>h n+C*rate n (max 1 (k n:ℝ))) =o[atTop] (fun n=>(n:ℝ)) :=
  predicateCost.add ((sublinear_rate k width).const_mul_left C)

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.log_width
#print axioms Paper7.CircuitBlocks.SparseCSP.combined_sublinear
