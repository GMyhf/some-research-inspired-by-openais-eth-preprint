import Paper7.AlgebraSquareProjection
import Paper7.AlgebraBinaryHomogenize
import Paper7.AlgebraEuclideanGridRate

/-! The quantitative border lower bound on the original square input with
alphabet equal to side. Degree extraction precedes the projection to the
smaller square. Its logarithmic overhead is absorbed in the lower bound. -/

namespace Paper7.BalancedFactors

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators

theorem graph_homogeneous {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]
    (p : E → Bool → V) (q : E → ℕ) : (graphPolynomial p q : Poly _ K).IsHomogeneous (Fintype.card V) := by
  classical
  apply IsHomogeneous.sum
  intro a _
  simpa using IsHomogeneous.prod (R:=K) univ (fun v : V => X (chosen p q (fun e _ => a e) v))
    (fun _ => 1) (fun v _ => isHomogeneous_X _ _)

namespace Square

open Grid EuclideanGaussian Filter
open scoped Topology

/-- Every original large-square degree-component border computation supplies
a genuine small-square one, with the actual paid coefficient compiler. -/
theorem restriction {n N q s : ℕ} (h : n≤N) (base : Fin q) (K : Type) [Field K]
    (hT : Border (binaryOutputs (SlotVar (@ends N) (fun _ => q)) K (Fintype.card (Vertex N)) s)
      (coefficients (Fintype.card (Vertex N)) (graphPolynomial ends (fun _ => q)))) :
    Border (binaryOutputs (SlotVar (@ends n) (fun _ => q)) K (Fintype.card (Vertex n))
      (2*s*(Fintype.card (Vertex N)+1)^2))
      (coefficients (Fintype.card (Vertex n)) (graphPolynomial ends (fun _ => q))) := by
  classical
  letI : Finite (SlotVar (@ends N) (fun _ => q)) := by unfold SlotVar Local; infer_instance
  let embed := squareSubgraph h
  let subst := embed.imageVariable (K:=K) base
  have hc := homogeneous_border subst (embed.image_affine base) _ (Fintype.card (Vertex n)) _ _ hT
  have hom := graph_homogeneous (K:=K) (@ends N) (fun _ => q)
  have he := homogeneousComponent_of_mem (m:=Fintype.card (Vertex N)) hom
  rw [if_pos rfl] at he
  unfold transfer at hc
  rw [recover_component,he] at hc
  exact (show eval₂Hom C subst (graphPolynomial (@ends N) (fun _ => q) : Poly _ K)=_ from
    square_projection h base K) ▸ hc

private theorem overhead {q s : ℕ} (hq : 2≤q) :
    logDim (2*s*(q^2+1)^2+1)≤logDim (s+1)+7*logDim q := by
  have hq1 : 1≤q^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hq4 : 1≤q^4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hq3 : 8≤q^3 := Nat.pow_le_pow_left hq 3
  have H : 2*s*(q^2+1)^2+1≤(s+1)*q^7 := calc
    _ ≤ 2*s*(2*q^2)^2+1 := by gcongr; omega
    _ = 8*s*q^4+1 := by ring
    _ ≤ (s+1)*(8*q^4) := by nlinarith
    _ ≤ (s+1)*(q^3*q^4) := by gcongr
    _ = _ := by ring
  have hp : 0<(2*s*(q^2+1)^2+1:ℕ) := by omega
  have HH : ((2*s*(q^2+1)^2+1:ℕ):ℝ)≤((s+1:ℕ):ℝ)*(q:ℝ)^7 := by exact_mod_cast H
  refine (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by exact_mod_cast hp) HH).trans_eq ?_
  rw [Real.logb_mul (by positivity : ((s+1:ℕ):ℝ)≠0) (by positivity : (q:ℝ)^7≠0),Real.logb_pow]
  norm_num [logDim]

/-- The rate grows superlinearly, with any constant overhead absorbable. -/
theorem rate_dominates (C0 : ℝ) (_hC : 0≤C0) : ∀ᶠ w : ℝ in atTop,C0*w≤rate w := by
  let t (w : ℝ) := 2+w
  have ht : Tendsto t atTop atTop := tendsto_atTop_add_const_left atTop 2 tendsto_id
  have he := (Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 3 one_ne_zero).comp ht
  filter_upwards [he.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (2*C0^8+2)] with w hh hw
  have hw2 : 2≤w := by linarith [show 0≤C0^8 by positivity]
  have hw0 : 0<w := by linarith
  have hL : 0<logarithm w := Real.logb_pos (by norm_num) (by linarith)
  change (Real.logb 2 (2+w))^3/(1*(2+w)+0)≤1 at hh
  rw [one_mul,add_zero,div_le_one (by linarith)] at hh
  have h3 : (logarithm w)^3≤2*w := by unfold logarithm; linarith
  have bound : C0*(logarithm w)^(3/8:ℝ)≤w^(1/4:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) (by positivity)
    rw [mul_pow,←Real.rpow_mul_natCast hL.le,←Real.rpow_mul_natCast hw0.le,
      show (3/8:ℝ)*(8:ℕ)=(3:ℕ) by norm_num,show (1/4:ℝ)*(8:ℕ)=(2:ℕ) by norm_num,
      Real.rpow_natCast,Real.rpow_natCast]
    have h1 := mul_le_mul_of_nonneg_left h3 (by positivity : 0≤C0^8)
    nlinarith [mul_le_mul_of_nonneg_right (show 2*C0^8≤w by linarith) hw0.le]
  unfold rate
  apply (le_div_iff₀ (by positivity)).mpr
  rw [show w^(5/4:ℝ)=w*w^(1/4:ℝ) by rw [←Real.rpow_one_add' hw0.le (by norm_num : 1+(1:ℝ)/4≠0)]; norm_num]
  nlinarith [mul_le_mul_of_nonneg_left bound hw0.le]

private theorem embedded {q : ℕ} (hq : 2≤q) (hw : 1≤logDim q) :
    side (logDim q)-2+1≤q-1 := by
  let w := logDim q
  have hwq : w≤q := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<q)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le
  have hL : 1≤logarithm w := by
    have H := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
      (by change 2≤2+logDim q; linarith : 2≤2+w)
    simpa [logarithm] using H
  have hD : 1≤divisor w := Real.one_le_rpow hL (by norm_num)
  have ht : 0≤tentative w := div_nonneg (Real.sqrt_nonneg _) (by change 0≤16*divisor w; linarith)
  have hs : (side w:ℝ)≤w := calc
    _ ≤ tentative w := Nat.floor_le ht
    _ ≤ Real.sqrt w := div_le_self (Real.sqrt_nonneg _) (show 1≤16*divisor w by linarith)
    _ ≤ w := (Real.sqrt_le_iff.mpr ⟨by dsimp [w]; linarith,by change 1≤w at hw; nlinarith [sq_nonneg (w-1)]⟩)
  have hi : side w≤q := by exact_mod_cast hs.trans hwq
  change side w-2+1≤q-1
  omega

/-- The original q-by-q square has q labels per edge. For every sufficiently
large q its degree-component border size has the original superpolynomial
lower bound, written in logarithmic form with an explicit absolute constant. -/
theorem full_grid_rate (K : Type) [Field K] : ∀ᶠ q : ℕ in atTop,
    let n := side (logDim q)-2+1
    ∀ (s : ℕ) (_system : Prices (Edge n) K (premium (Edge n))),
      Border (binaryOutputs (SlotVar (@ends (q-1)) (fun _ => q)) K (Fintype.card (Vertex (q-1))) s)
        (coefficients (Fintype.card (Vertex (q-1))) (graphPolynomial ends (fun _ => q))) →
      rate (logDim q)/128 ≤ logDim (s+1) := by
  have ht : Tendsto logDim atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grid_rate K,ht.eventually (rate_dominates 896 (by norm_num)),ht.eventually_ge_atTop 1,eventually_ge_atTop 2]
    with q H hb hw hq
  dsimp only
  intro s system T
  have small := restriction (embedded hq hw) (⟨0,by omega⟩ : Fin q) K T
  have hc := H _ system small
  have hq' : q-1+1=q := by omega
  have hcard : Fintype.card (Vertex (q-1))=q^2 := by simp [Vertex,hq',pow_two]
  rw [hcard] at hc
  linarith [overhead (s:=s) hq]

#print axioms graph_homogeneous
#print axioms restriction
#print axioms rate_dominates
#print axioms full_grid_rate

end Square

end Paper7.BalancedFactors
