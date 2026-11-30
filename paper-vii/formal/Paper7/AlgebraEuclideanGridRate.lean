import Paper7.AlgebraEuclideanSchedule
import Paper7.AlgebraEuclideanGaussian

/-! The asymptotic square-grid exponent with the actual Gaussian premium,
actual floor side, actual binary-gate cost, and fixed-degree border semantics. -/

namespace Paper7.BalancedFactors.Square

open Filter EuclideanCuts Grid EuclideanGaussian
open scoped Topology

/-- At all sufficiently large alphabets the source floor schedule yields
an explicit constant in the `5/4`–`3/8` border gate lower bound. -/
theorem grid_rate (K : Type) [Field K] : ∀ᶠ q : ℕ in atTop,
    let w := logDim q
    let n := side w-2+1
    ∀ (s : ℕ) (_system : Prices (Edge n) K (premium (Edge n))),
      Border (binaryOutputs (SlotVar (@ends n) (fun _ => q)) K (Fintype.card (Vertex n)) s)
        (coefficients (Fintype.card (Vertex n)) (graphPolynomial ends (fun _ => q))) →
      rate w/64 ≤ logDim (s+1) := by
  have ht : Tendsto logDim atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually eventual_side,ht.eventually_ge_atTop (16*Real.exp 1),eventually_ge_atTop 2]
    with q hs hw hq
  let w := logDim q
  let n := side w-2+1
  let b := (n+1) ⌈/⌉ 3
  have hn : 1≤n := by dsimp [n]; omega
  have hr : n+1=side w := by dsimp [n]; have h := hs.2.1; change 2≤side w at h; omega
  dsimp only
  intro s system hT
  let m := Fintype.card (Edge n)
  have hm : 0<m := by dsimp [m,Edge]; simp; positivity
  have hp : 0<premium (Edge n) := premium_pos _
  have hb : 0<b := by
    have h := ceilDiv_le_iff_le_mul (a:=3) (b:=n+1) (c:=0) (by decide)
    change 0<(n+1) ⌈/⌉ 3; omega
  have hm2 : (m:ℝ)≤2*(side w:ℝ)^2 := by
    rw [←hr]; dsimp [m,Edge]; simp; nlinarith
  have scale := sufficient_scale hw (show 0<(m:ℝ) by exact_mod_cast hm)
    (show (1:ℝ)≤b by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb.ne') hp.le (premium_upper _) hm2
  have rank := circuit_cost hn system hp q s hq scale hT
  have hw0 : 0≤w := by have h := hs.1; change 128≤w at h; linarith
  have hD : 0<divisor w := Real.rpow_pos_of_pos (Real.logb_pos (by norm_num : (1:ℝ)<2) (by linarith : 1<2+w)) _
  have hside := Nat.floor_le (show 0≤tentative w from div_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hr2 : (2:ℝ)≤side w := by exact_mod_cast hs.2.1
  have hraw := (le_div_iff₀ (by positivity : 0<16*divisor w)).mp (hr2.trans hside)
  exact rate_lower hs.1 hs.2.2 b (hr ▸ (ceilDiv_le_iff_le_mul (a:=3) (by decide)).mp le_rfl) s rank
    ((le_div_iff₀ hD).mpr (by linarith))

#print axioms grid_rate

end Paper7.BalancedFactors.Square
