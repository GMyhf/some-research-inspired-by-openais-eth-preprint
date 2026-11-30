import Paper7.AlgebraBalancedWires
import Paper7.AlgebraBalancedProgram
import Paper7.AlgebraGridCut

/-! Finite Euclidean GE2 for actual binary circuits and actual square grids.
The explicit price premise and alphabet-size condition are shared by the
exact and degree-component border statements. -/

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
theorem graph_obstruction {δ : ℝ} (system : Prices E K δ) (hδ : 0<δ)
    (p : E → Bool → V) (root : V) (conn : ∀v,Relation.ReflTransGen (Adj p) root v)
    (hd : 2≤Fintype.card V) (q s b : ℕ) (hq : 2≤q) (hm : 0<Fintype.card E) (hb : 0<b)
    (cut : ∀U∈eligible V (Fintype.card V),b≤(boundary p (color U)).card)
    (hscale : 4*(Fintype.card E:ℝ)*δ*Real.logb 2 (8*Real.exp 1*Fintype.card E/b) ≤ logDim q)
    (hT : Border (binaryOutputs (SlotVar p (fun _ => q)) K (Fintype.card V) s)
      (coefficients (Fintype.card V) (graphPolynomial p (fun _ => q)))) :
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
  have closed := graph_border p (fun _ => q) (fun _ => show 1≤q from by omega) hd N (binary_border _ _ _ _ hT)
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

def ends {n : ℕ} (e : Edge n) (b : Bool) := if b then Grid.target e else Grid.source e

private theorem step {n : ℕ} (e : Edge n) : Adj ends (Grid.source e) (Grid.target e) := ⟨e,false,rfl,rfl⟩

theorem connected {n : ℕ} (v : Vertex n) : Relation.ReflTransGen (Adj ends) ((0,0) : Vertex n) v := by
  obtain ⟨i,j⟩ := v
  have hor (i : Fin (n+1)) : Relation.ReflTransGen (Adj ends) ((0,0) : Vertex n) (i,0) := by
    induction i using Fin.induction with
    | zero => exact .refl
    | succ k ih => exact ih.tail (step (Sum.inr (k,0)))
  induction j using Fin.induction with
  | zero => exact hor i
  | succ k ih => exact ih.tail (step (Sum.inl (i,k)))

/-- Every source-balanced subset of the R×R grid has at least ceiling(R/3)
actual crossing edges, with the strict lower/inclusive upper size convention. -/
theorem cut_lower {n : ℕ} (U : Finset (Vertex n)) (hu : U∈eligible (Vertex n) (Fintype.card (Vertex n))) :
    (n+1) ⌈/⌉ 3 ≤ (boundary ends (color U)).card := by
  classical
  have bal := (Finset.mem_filter.mp hu).2
  have hV : Fintype.card (Vertex n)=(n+1)^2 := by simp [Vertex,pow_two]
  rw [hV] at bal
  have hc := Grid.grid_balanced_cut (color U) (by
    intro b
    cases b with
    | false =>
      have hh : Nat.card {v : Vertex n // color U v=false}=Fintype.card (Vertex n)-U.card := by
        simp [Nat.card_eq_fintype_card,Fintype.card_subtype,color,Finset.filter_notMem_eq_sdiff,Finset.card_sdiff]
      rw [hh,hV]; omega
    | true =>
      have hh : Nat.card {v : Vertex n // color U v=true}=U.card := by
        simp [Nat.card_eq_fintype_card,Fintype.card_subtype,color,Finset.filter_mem_eq_inter]
      rw [hh]; omega)
  simpa [Grid.Crossing,boundary,ends,Nat.card_eq_fintype_card,Fintype.card_subtype] using hc

/-- Square-grid version of the full prime-alphabet border-cost implication. -/
theorem circuit_cost {n : ℕ} (hn : 1≤n) {δ : ℝ} (system : Prices (Edge n) K δ) (hδ : 0<δ)
    (q s : ℕ) (hq : 2≤q)
    (hscale : 4*(Fintype.card (Edge n):ℝ)*δ*Real.logb 2 (8*Real.exp 1*Fintype.card (Edge n)/(((n+1) ⌈/⌉ 3 : ℕ):ℝ)) ≤ logDim q)
    (hT : Border (binaryOutputs (SlotVar (@ends n) (fun _ => q)) K (Fintype.card (Vertex n)) s)
      (coefficients (Fintype.card (Vertex n)) (graphPolynomial ends (fun _ => q)))) :
    logDim q*Real.sqrt (((n+1) ⌈/⌉ 3 : ℕ):ℝ)/2 < logDim (3*s+1) := by
  apply graph_obstruction system hδ ends (0,0) connected _ q s _ hq _ _ cut_lower hscale hT
  · simp only [Vertex,Fintype.card_prod,Fintype.card_fin]; nlinarith
  · simp [Edge]; positivity
  · exact Nat.pos_of_ne_zero (by intro h; have he := ceilDiv_le_iff_le_mul (a:=3) (b:=n+1) (c:=0) (by decide); omega)

#print axioms connected
#print axioms cut_lower
#print axioms circuit_cost

end Square

#print axioms graph_obstruction

end Paper7.BalancedFactors
