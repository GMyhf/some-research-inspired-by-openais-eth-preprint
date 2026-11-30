import Paper7.DenseGridTraceRate

/-! The quantitative E3 alphabet is exactly two special colors plus
2^w-2 ordinary colors, and log₂(2^w-2)-w tends to zero. -/
noncomputable section
namespace Paper7.DenseGridPrice
open Filter BalancedFactors BalancedFactors.Square EuclideanCuts Grid Checkerboard ProductContraction
open scoped Topology

def ordinaryColors (w : ℕ) := 2^w-2

theorem grows : Tendsto ordinaryColors atTop atTop := by
  refine tendsto_atTop.mpr (fun b => ?_)
  filter_upwards [eventually_ge_atTop (b+2)] with w hw
  have h := Nat.lt_two_pow_self (n:=w)
  unfold ordinaryColors;omega

theorem logarithmic_width : Tendsto (fun w : ℕ => logDim (ordinaryColors w) - w) atTop (𝓝 0) := by
  have powers : Tendsto (fun w : ℕ => (2:ℝ)^w) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have frac : Tendsto (fun w : ℕ => (2:ℝ)/2^w) atTop (𝓝 0) := tendsto_const_nhds.div_atTop powers
  have ratio : Tendsto (fun w : ℕ => 1-(2:ℝ)/2^w) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub frac
  have log := (Real.continuousAt_logb (b:=2) (by norm_num : (1:ℝ)≠0)).tendsto.comp ratio
  have same : (fun w : ℕ => logDim (ordinaryColors w) - w) =ᶠ[atTop] (fun w : ℕ => Real.logb 2 (1-2/(2:ℝ)^w)) := by
    filter_upwards [eventually_ge_atTop 2] with w hw
    have p : 4≤(2:ℕ)^w := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hw
    have rp : (2:ℝ)<2^w := by exact_mod_cast (show 2<(2:ℕ)^w by omega)
    have sub : ((ordinaryColors w : ℕ):ℝ)=(2:ℝ)^w-2 := by
      simp only [ordinaryColors,Nat.cast_sub (show 2≤(2:ℕ)^w by omega),Nat.cast_pow,Nat.cast_ofNat]
    have nonzero : (2:ℝ)^w≠0 := by positivity
    rw [show 1-2/(2:ℝ)^w = ((2:ℝ)^w-2)/2^w by field_simp,Real.logb_div (by linarith) nonzero]
    rw [logDim,sub,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
  apply Tendsto.congr' same.symm
  simpa only [Function.comp_apply,Real.logb_one] using log

theorem dyadic : ∀ᶠ w : ℕ in atTop,
    let q := ordinaryColors w
    let width := logDim q
    let n := side width-2+1
    let g := graph n
    Fintype.card (Bool ⊕ Fin q)=2^w ∧
    ∀ (_system : Prices (Edge n) (ZMod 2) (EuclideanGaussian.premium (Edge n))) (b p : ℕ)
      (_hb : 0<b) (_hp : b*(n+1)^2+1≤p)
      (t : RationalCircuit.Trace (RawPair g.left g.right (Bool ⊕ Fin q)) ℤ),
      DenseRuns g.left g.right p b t → rate width/128 ≤ logDim (t.length+1) := by
  filter_upwards [grows.eventually trace_rate,eventually_ge_atTop 2] with w h hw
  refine ⟨?_,h⟩
  have p : 4≤(2:ℕ)^w := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hw
  simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,ordinaryColors];omega

end Paper7.DenseGridPrice
#print axioms Paper7.DenseGridPrice.logarithmic_width
#print axioms Paper7.DenseGridPrice.dyadic
