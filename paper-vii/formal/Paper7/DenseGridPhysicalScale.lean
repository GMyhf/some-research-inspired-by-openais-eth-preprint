import Paper7.DenseGridPhysicalFile
import Paper7.DenseRootGridRate

/-! Geometric control on the actual square, which has R² vertices.
The root graph size counts its real binary-expanded wires. -/
noncomputable section
namespace Paper7.DenseGridPrice.Physical
open Filter EuclideanCuts BalancedFactors.Square
open scoped Topology

def edgeWidth (w : ℕ) := logDim (ordinaryColors w)
def gridSide (w : ℕ) := side (edgeWidth w)-2+1
def scale (w : ℕ) := D (gridSide w)+M (gridSide w) w

theorem parameters : ∀ᶠ w : ℕ in atTop,
    0<gridSide w ∧ D (gridSide w)≤w ∧ w≤2*edgeWidth w ∧ 0<scale w ∧ scale w≤3*(w+1)^2 := by
  have dist := logarithmic_width.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0:ℝ)<1))
  filter_upwards [log_grows.eventually eventual_side,dist,eventually_ge_atTop 2] with w schedule near hw
  let v:=edgeWidth w
  have vpos : 128≤v:=schedule.1
  have sidepos : 2≤side v:=schedule.2.1
  have reg : gridSide w+1=side v:=by change side v-2+1+1=side v;omega
  have δ : |v-w|<1 := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,edgeWidth,v] using near
  have lt:=abs_lt.mp δ
  have wpos : (2:ℝ)≤w:=by exact_mod_cast hw
  have upper : v≤w := by
    have h:=Nat.pow_le_pow_right (n:=2) (by decide : 0<(2:ℕ)) hw
    have pos : 0<ordinaryColors w:=by change 0<2^w-2;omega
    change Real.logb 2 (ordinaryColors w)≤(w:ℝ)
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by exact_mod_cast pos)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.sub_le (2^w) 2
  have hlog : 1≤logarithm v:=by
    have le:=Real.logb_le_logb_of_le (by norm_num:(1:ℝ)<2) (by norm_num:(0:ℝ)<2) (show (2:ℝ)≤2+v by linarith)
    simpa only [Real.logb_self_eq_one (by norm_num:(1:ℝ)<2),logarithm] using le
  have hdiv : 1≤divisor v:=Real.one_le_rpow hlog (by norm_num)
  have len:(side v:ℝ)≤Real.sqrt v:=
    (Nat.floor_le (show 0≤tentative v by exact div_nonneg (Real.sqrt_nonneg _) (by change 0≤16*divisor v;linarith))).trans
       (div_le_self (Real.sqrt_nonneg _) (by change 1≤16*divisor v;linarith))
  have dim : D (gridSide w)≤w := by
    rw [D,reg]
    have sq:=((sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mpr len).trans_eq (Real.sq_sqrt (by linarith))
    exact_mod_cast sq.trans upper
  have Mle : M (gridSide w) w≤2*w*D (gridSide w) := by unfold M D;nlinarith
  refine ⟨Nat.zero_lt_succ _,dim,by change (w:ℝ)≤2*v;linarith,by unfold scale D;positivity,?_⟩
  unfold scale
  have ext:=Nat.mul_le_mul_left (2*w) dim
  nlinarith only [dim,Mle,ext]

theorem grid_absorption (L : ℕ→ℕ) (c : ℝ) (p b : ℕ→ℕ)
    (pos : ∀ᶠ w in atTop,0<p w) (packet : ∀ᶠ w in atTop,L w^1000≤scale w)
    (values : (w:ℕ)→Keys (gridSide w) w→FinitePrecision.Word (p w)) :
    ∀ᶠ w in atTop,Real.exp (c*((L w:ℝ)*Real.log (scale w)))≤((file (gridSide w) w (p w) (b w) (values w)).length:ℝ) :=
  DenseRootPacketStream.explicit_absorption scale L _ 3 c (parameters.mono (fun _ h=>h.2.2.2.1))
    (parameters.mono (fun _ h=>h.2.2.2.2)) packet
    ((parameters.and pos).mono (fun w h=>values_fit _ _ _ _ h.1.1 h.2 (values w)))

end Paper7.DenseGridPrice.Physical
#print axioms Paper7.DenseGridPrice.Physical.parameters
#print axioms Paper7.DenseGridPrice.Physical.grid_absorption
