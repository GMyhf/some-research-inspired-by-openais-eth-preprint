import Paper7.CircuitBlocksPairs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Sqrt

/-! The physical edge/degree price in the original source. The lower
bound holds for the actual pair-gate graph with an explicit constant. -/

namespace Paper7.CircuitBlocks
open SharedCircuit

noncomputable def fee (M d : ℕ) : ℝ :=
  if M=0 then 0 else (M:ℝ)/Real.sqrt (Real.logb 2 (2+(M:ℝ)/d))

theorem fee_nonneg (M d : ℕ) : 0≤fee M d := by
  unfold fee
  split <;> positivity

theorem normalized_rate {w M d h : ℕ} (large : 4≤w)
    (obstruction : w*(w-1-h)≤2*d*(w+M)) (bounded : d≤2*M) :
    (w:ℝ)≤68*((h:ℝ)+fee M d) := by
  have hc := fee_nonneg M d
  by_cases direct : w≤4*h
  · have d' : (w:ℝ)≤4*(h:ℝ) := by exact_mod_cast direct
    nlinarith only [d',hc,show 0≤(h:ℝ) by positivity]
  · have half : w≤2*(w-1-h) := by omega
    have bulkNat : w*w≤4*d*(w+M) := by nlinarith only [Nat.mul_le_mul_left w half,obstruction]
    have big : (w:ℝ)*(w:ℝ)≤4*(d:ℝ)*(w+M) := by exact_mod_cast bulkNat
    have degree : (d:ℝ)≤2*(M:ℝ) := by exact_mod_cast bounded
    have wp : 0<(w:ℝ) := by exact_mod_cast (by omega : 0<w)
    have dp : 0<(d:ℝ) := by
      by_contra! bad
      have zero : (d:ℝ)=0 := le_antisymm bad (by positivity)
      rw [zero] at big
      nlinarith
    have mp : 0<(M:ℝ) := by linarith
    have mass : (w:ℝ)≤16*M := by
      by_contra! small
      have sumsmall : (w:ℝ)+M≤2*w := by linarith
      have both := mul_le_mul degree sumsmall (by positivity : 0≤(w:ℝ)+M) (by positivity)
      nlinarith [mul_lt_mul_of_pos_right small wp]
    let r : ℝ := (M:ℝ)/d
    have ratio : r*(w:ℝ)^2≤4*(M:ℝ)*(w+M) := by
      have q : r*d=(M:ℝ) := div_mul_cancel₀ _ dp.ne'
      have b := mul_le_mul_of_nonneg_left big (show 0≤r by dsimp [r]; positivity)
      calc
        r*(w:ℝ)^2 ≤ r*(4*d*(w+M)) := by simpa only [sq] using b
        _ = _ := by rw [show r*(4*d*(w+M))=4*(r*d)*(w+M) by ring,q]
    have nn : 0≤r := by dsimp [r]; positivity
    have lpos : 0<Real.logb 2 (2+r) := Real.logb_pos (by norm_num) (by linarith)
    have low : (1/2:ℝ)≤Real.log 2 := by
      have a := Real.one_sub_inv_le_log_of_pos (show 0<(2:ℝ) by norm_num)
      norm_num at a ⊢
      linarith
    have logcap : Real.logb 2 (2+r)≤2*(2+r) := by
      rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
      have a := Real.log_le_sub_one_of_pos (show 0<2+r by linarith)
      nlinarith [mul_le_mul_of_nonneg_left low (show 0≤2*(2+r) by linarith)]
    have scale := mul_le_mul_of_nonneg_right logcap (show 0≤(w:ℝ)^2 by positivity)
    have s := Real.sq_sqrt lpos.le
    have root : (w:ℝ)*Real.sqrt (Real.logb 2 (2+r))≤4*(w+M) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      calc
        ((w:ℝ)*Real.sqrt (Real.logb 2 (2+r)))^2 = Real.logb 2 (2+r)*(w:ℝ)^2 := by rw [mul_pow,s,mul_comm]
        _ ≤ _ := by nlinarith only [scale,ratio,sq_nonneg ((M:ℝ)),mul_nonneg wp.le mp.le]
    have mn : M≠0 := by exact_mod_cast mp.ne'
    have f : (w:ℝ)≤68*fee M d := by
      rw [fee,if_neg mn]
      change (w:ℝ)≤68*((M:ℝ)/Real.sqrt (Real.logb 2 (2+r)))
      rw [←mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.2 lpos)]
      linarith
    nlinarith only [f,show 0≤(h:ℝ) by positivity]

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E]

theorem pair_rate (w h d : ℕ) (large : 4≤w) (L : Layout w (Pairs.circuit w).gates B E)
    (legal : Respects L (Pairs.circuit w).table) (privateCap : ∀b,(L.privateNames b).card≤h)
    (degree : ∀b,(L.slots b).card≤d) (maximal : ∃b,(L.slots b).card=d) :
    (w:ℝ)≤68*((h:ℝ)+fee (Fintype.card E) d) := by
  obtain ⟨b,hb⟩ := maximal
  have bound : d≤2*Fintype.card E := by
    rw [←hb,←L.slot_total]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (L.slots j).card) (Finset.mem_univ b)
  exact normalized_rate large (L.pair_bound _ (Pairs.original w).1 legal h d privateCap degree) bound

end Paper7.CircuitBlocks
#print axioms Paper7.CircuitBlocks.pair_rate
