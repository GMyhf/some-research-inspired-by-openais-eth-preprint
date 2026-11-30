import Paper7.AlgebraEuclideanGridRate

/-! The square-grid price tests only coefficients indexed by one color table at every vertex. Other degree-D coefficients of the target polynomial may be arbitrary. -/
namespace Paper7.BalancedFactors

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators

variable {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]

omit [Fintype V] in
private theorem color_injective : Function.Injective (color (V:=V)) := by
  intro U W h
  ext v
  simpa only [color,decide_eq_decide] using congrFun h v

/-- Full circuit-cost form for a connected graph, with one summand per
balanced subset, in the degree-component Zariski-border model. -/
theorem slot_obstruction {δ : ℝ} (system : Prices E K δ) (hδ : 0<δ)
    (p : E → Bool → V) (root : V) (conn : ∀v,Relation.ReflTransGen (Adj p) root v)
    (hd : 2≤Fintype.card V) (q s b : ℕ) (hq : 2≤q) (hm : 0<Fintype.card E) (hb : 0<b)
    (cut : ∀U∈eligible V (Fintype.card V),b≤(boundary p (color U)).card)
    (hscale : 4*(Fintype.card E:ℝ)*δ*Real.logb 2 (8*Real.exp 1*Fintype.card E/b) ≤ logDim q)
    (T : Exponents (SlotVar p (fun _ => q)) (Fintype.card V) → K)
    (wires : T ∘ slotIndex p (fun _ => q) = wireTensor (fun _ => q))
    (hT : Border (binaryOutputs (SlotVar p (fun _ => q)) K (Fintype.card V) s)
      T) :
    logDim q*Real.sqrt b/2 < logDim (3*s+1) := by
  classical
  let N := 3*s+1
  let A₀ := eligible V (Fintype.card V)
  let A := A₀.image color
  have hw : 0<logDim q := Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1<q))
  have hm' : 0<(Fintype.card E:ℝ) := by exact_mod_cast hm
  have hsum : (∑ _:E, logDim q)=(Fintype.card E:ℝ)*logDim q := by simp
  have mag (c : V → Bool) : magnitude p c (fun _ => logDim q) = logDim q*Real.sqrt (boundary p c).card := by
    simp [magnitude,Real.sqrt_mul (by positivity : 0≤((boundary p c).card:ℝ)),Real.sqrt_sq hw.le,mul_comm]
  have closed := circuit_border p (fun _ => q) (fun _ => show 1≤q from by omega) hd N T (binary_border _ _ _ _ hT)
  rw [wires] at closed
  have ineq := wire_inequality system hδ p (fun _ => q) (fun _ => show 1≤q from by omega)
    (hsum ▸ mul_pos hm' hw) _ _ (fun _ => show 1≤N from by omega) closed
  have hcut : ∀c∈A,b≤(boundary p c).card := by
    intro c hc
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hc
    exact cut U hU
  apply rank_obstruction p root conn A _ _ _ b hw hδ hm hb hcut hscale
  · let f (U : Finset V) := penalty (logDim q) δ (logDim N) (Fintype.card E) (boundary p (color U)).card
    rw [show A=A₀.image color from rfl,Finset.sum_image (fun _ _ _ _ he => color_injective he)]
    change 1≤∑ U ∈ A₀,f U
    rw [←Finset.sum_attach A₀ f]
    simpa only [f,mag,hsum,deficit,penalty,Finset.univ_eq_attach] using ineq

namespace Square
open Grid
/-- Square-grid version of the full prime-alphabet border-cost implication. -/
theorem slot_cost {n : ℕ} (hn : 1≤n) {δ : ℝ} (system : Prices (Edge n) K δ) (hδ : 0<δ)
    (q s : ℕ) (hq : 2≤q)
    (hscale : 4*(Fintype.card (Edge n):ℝ)*δ*Real.logb 2 (8*Real.exp 1*Fintype.card (Edge n)/(((n+1) ⌈/⌉ 3 : ℕ):ℝ)) ≤ logDim q)
    (T : Exponents (SlotVar (@ends n) (fun _ => q)) (Fintype.card (Vertex n)) → K)
    (wires : T ∘ slotIndex ends (fun _ => q) = wireTensor (fun _ => q))
    (hT : Border (binaryOutputs (SlotVar (@ends n) (fun _ => q)) K (Fintype.card (Vertex n)) s)
      T) :
    logDim q*Real.sqrt (((n+1) ⌈/⌉ 3 : ℕ):ℝ)/2 < logDim (3*s+1) := by
  apply slot_obstruction system hδ ends (0,0) connected _ q s _ hq _ _ cut_lower hscale T wires hT
  · simp only [Vertex,Fintype.card_prod,Fintype.card_fin]; nlinarith
  · simp [Edge]; positivity
  · exact Nat.pos_of_ne_zero (by intro h; have he := ceilDiv_le_iff_le_mul (a:=3) (b:=n+1) (c:=0) (by decide); omega)



open Filter EuclideanCuts Grid EuclideanGaussian
open scoped Topology

/-- At all sufficiently large alphabets the source floor schedule yields
an explicit constant in the `5/4`–`3/8` border gate lower bound. -/
theorem slot_grid_rate (K : Type) [Field K] : ∀ᶠ q : ℕ in atTop,
    let w := logDim q
    let n := side w-2+1
    ∀ (s : ℕ) (_system : Prices (Edge n) K (premium (Edge n)))
      (T : Exponents (SlotVar (@ends n) (fun _ => q)) (Fintype.card (Vertex n)) → K),
      T ∘ slotIndex ends (fun _ => q) = wireTensor (fun _ => q) →
      Border (binaryOutputs (SlotVar (@ends n) (fun _ => q)) K (Fintype.card (Vertex n)) s)
        T →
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
  intro s system T hwires hT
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
  have rank := slot_cost hn system hp q s hq scale T hwires hT
  have hw0 : 0≤w := by have h := hs.1; change 128≤w at h; linarith
  have hD : 0<divisor w := Real.rpow_pos_of_pos (Real.logb_pos (by norm_num : (1:ℝ)<2) (by linarith : 1<2+w)) _
  have hside := Nat.floor_le (show 0≤tentative w from div_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hr2 : (2:ℝ)≤side w := by exact_mod_cast hs.2.1
  have hraw := (le_div_iff₀ (by positivity : 0<16*divisor w)).mp (hr2.trans hside)
  exact rate_lower hs.1 hs.2.2 b (hr ▸ (ceilDiv_le_iff_le_mul (a:=3) (by decide)).mp le_rfl) s rank
    ((le_div_iff₀ hD).mpr (by linarith))

end Square
#print axioms Square.slot_grid_rate
end Paper7.BalancedFactors
