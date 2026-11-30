import Paper7.NativeDfsStoredCreationWork
/-! The complete spin sum is used only at the actual public cutoff.
At small root log-ratio its direct exponential is within the original
fee; at large ratio every direct leaf fits the shared threshold. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rate
open History Control

theorem sqrt_compare {l:ℕ} (pos:0<l):Real.sqrt l≤2*(l.sqrt:ℝ):=by
  have high:(l:ℝ)<((l.sqrt:ℝ)+1)^2:=by exact_mod_cast Nat.lt_succ_sqrt' l
  have one:(1:ℝ)≤l.sqrt:=by exact_mod_cast (Nat.sqrt_pos.mpr pos)
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  exact high.le.trans (by gcongr;linarith)

theorem within_threshold {s l m:ℕ} (lp:0<l) (small:m≤NativePrinted.leafThreshold s l):
    (m:ℝ)≤2*share s l 0+1:=by
  let k:=l.sqrt
  have kp:0<k:=Nat.sqrt_pos.mpr lp
  have product:m*k≤s+k:=(Nat.mul_le_mul_right k small).trans ((Nat.div_mul_le_self (s+k-1) k).trans (Nat.sub_le ..))
  have pr:(m:ℝ)*k≤s+k:=by exact_mod_cast product
  have sl:0<Real.sqrt l:=Real.sqrt_pos.mpr (by exact_mod_cast lp)
  have ck:0<(k:ℝ):=by exact_mod_cast kp
  have wh:Real.sqrt l≤2*(k:ℝ):=sqrt_compare lp
  have a:(m:ℝ)≤(s:ℝ)/k+1:=by rw [div_add_one ck.ne',le_div_iff₀ ck];exact pr
  rw [share,pow_zero,mul_one,←mul_div_assoc]
  apply a.trans (add_le_add_right _ 1)
  rw [div_le_div_iff₀ ck sl]
  nlinarith only [mul_le_mul_of_nonneg_left wh (Nat.cast_nonneg s)]

def stopFactor (C:ℕ):=C*(Depth.threshold C+2)+4

theorem spin_exponent {C:ℕ} (a:Leaf) (legal:Legal a) (root:RootBounds a.h.g C)
    (off:keeps (Depth.threshold C) a.r=false):
    (a.n.graph.E:ℝ)≤(stopFactor C:ℝ)*CircuitBlocks.fee a.h.g.s a.h.g.delta+1:=by
  let g:=a.h.g;let s:=g.s;let δ:=g.delta;let l:=(s/δ).log2;let D:=Real.logb 2 (2+(s:ℝ)/δ)
  have p:0<δ:=root.positive;have sp:0<s:=root.positive.trans_le root.degreeSize
  have ratio:0≤(s:ℝ)/δ:=by positivity
  have dp:0<D:=Real.logb_pos (by norm_num) (by linarith)
  have fee:0≤CircuitBlocks.fee s δ:=CircuitBlocks.fee_nonneg ..
  have test:¬(Depth.threshold C≤l ∧ NativePrinted.leafThreshold s l<a.n.graph.E):=by
    change decide (Depth.threshold C≤(a.n.scale/a.n.delta).log2 ∧ NativePrinted.leafThreshold a.n.scale (a.n.scale/a.n.delta).log2<a.n.graph.E)=false at off
    rw [legal.bounds.scale,legal.bounds.delta] at off;exact of_decide_eq_false off
  change (a.n.graph.E:ℝ)≤(stopFactor C:ℝ)*CircuitBlocks.fee s δ+1
  by_cases high:Depth.threshold C≤l
  · have bound:a.n.graph.E≤NativePrinted.leafThreshold s l:=Nat.le_of_not_gt (fun h=>test ⟨high,h⟩)
    have lp:0<l:=(show 0<Depth.threshold C by unfold Depth.threshold;positivity).trans_le high
    have u:share s l 0≤2*CircuitBlocks.fee s δ:=root_fee sp p lp
    have result:=within_threshold lp bound
    unfold stopFactor;push_cast
    nlinarith only [result,u,mul_nonneg (mul_nonneg (Nat.cast_nonneg C) (show 0≤(Depth.threshold C:ℝ)+2 by positivity)) fee]
  · have m:a.n.graph.E≤C*s:=(Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide:0<8))).trans (legal.bounds.path.trans root.wire)
    have logs:D≤(Depth.threshold C:ℝ)+2:=(floor_log s δ p).trans (add_le_add_right (Nat.cast_le.mpr (Nat.le_of_not_ge high)) 2)
    have r:Real.sqrt D≤(Depth.threshold C:ℝ)+2:=by
      apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      nlinarith only [logs,sq_nonneg (Depth.threshold C:ℝ),show 0≤(Depth.threshold C:ℝ) by positivity]
    have w:(s:ℝ)≤((Depth.threshold C:ℝ)+2)*CircuitBlocks.fee s δ:=by
      rw [CircuitBlocks.fee,if_neg sp.ne',←mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr dp)]
      nlinarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg s)]
    have mr:(a.n.graph.E:ℝ)≤C*s:=by exact_mod_cast m
    unfold stopFactor;push_cast
    nlinarith only [mr,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg C),fee]

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.spin_exponent
