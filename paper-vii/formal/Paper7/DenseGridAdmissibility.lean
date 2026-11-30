import Paper7.DenseGridPhysicalScale
import Paper7.NativePhysicalActiveGrid

/-! The unaltered floor schedule is simultaneously small compared with
alphabet width and large enough to put the real binary graph in the
printed degree and active-root regimes. -/
noncomputable section
namespace Paper7.DenseGridPrice.Physical
open Filter EuclideanCuts BalancedFactors.Square Real
open scoped Topology

theorem square_bounds (b:ℕ) : ∀ᶠ v:ℝ in atTop,
    (b:ℝ)*(side v:ℝ)^2≤v ∧ 2*v≤(side v:ℝ)^4 := by
  let t:=fun v:ℝ=>2+v
  have lift_:Tendsto t atTop atTop:=tendsto_atTop_add_const_left atTop 2 tendsto_id
  have grows:Tendsto divisor atTop atTop:=(tendsto_rpow_atTop (by norm_num:0<(3/4:ℝ))).comp
    ((Real.tendsto_logb_atTop (by norm_num:1<(2:ℝ))).comp lift_)
  have small:=((Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 3 one_ne_zero).comp lift_).eventually_le_const
    (by norm_num:0<(1/(4*32^4):ℝ))
  filter_upwards [eventual_side,grows.eventually_ge_atTop ((b:ℝ)+1),small] with v sched div_ ratio
  let a:=32*divisor v
  have vp:0<v:=by linarith [sched.1]
  have dv:0<divisor v:=by linarith [(Nat.cast_nonneg b : (0:ℝ)≤b)]
  have av:0<a:=by dsimp only [a];positivity
  have lim : 2*a^4≤v:=by
    change (Real.logb 2 (2+v))^3/(1*(2+v)+0)≤1/(4*32^4) at ratio
    rw [one_mul,add_zero,div_le_iff₀ (by linarith)] at ratio
    have l0:0≤logarithm v:=Real.logb_nonneg (by norm_num) (by linarith)
    have q:(divisor v)^4=(logarithm v)^3:=by
      rw [divisor,←Real.rpow_mul_natCast l0,show (3/4:ℝ)*(4:ℕ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    dsimp only [a];rw [mul_pow,q]
    change (logarithm v)^3≤_ at ratio
    linarith [sched.1]
  have floor_: (side v:ℝ)≤Real.sqrt v/(16*divisor v):=Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (by positivity))
  have sq: ((side v:ℝ)*(16*divisor v))^2≤v:=
    ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr ((le_div_iff₀ (by positivity)).mp floor_)).trans_eq (Real.sq_sqrt vp.le)
  have bbound:(b:ℝ)≤(16*divisor v)^2:=by nlinarith only [div_,(Nat.cast_nonneg b : (0:ℝ)≤b),sq_nonneg (16*divisor v-1)]
  have above:Real.sqrt v≤(side v:ℝ)*a:=(div_le_iff₀ av).mp sched.2.2
  have p4: v*v≤(side v:ℝ)^4*a^4:=by
    have h:=pow_le_pow_left₀ (Real.sqrt_nonneg _) above 4
    rw [mul_pow,show (Real.sqrt v)^4=((Real.sqrt v)^2)^2 by ring,Real.sq_sqrt vp.le,pow_two v] at h
    exact h
  constructor
  · have use:=mul_le_mul_of_nonneg_left bbound (sq_nonneg (side v:ℝ))
    nlinarith only [sq,use]
  · apply le_of_mul_le_mul_right (a:=a^4) _ (by positivity)
    have use:=mul_le_mul_of_nonneg_left lim vp.le
    nlinarith only [use,p4]

theorem grid_side_growth (b:ℕ) : ∀ᶠ w:ℕ in atTop, b*D (gridSide w)≤w ∧ w≤D (gridSide w)^2 := by
  have close_:=logarithmic_width.eventually (Metric.ball_mem_nhds (0:ℝ) (by norm_num:(0:ℝ)<1))
  filter_upwards [log_grows.eventually (square_bounds b),log_grows.eventually eventual_side,parameters,close_] with w sq sc par near
  let v:=edgeWidth w
  have reg:gridSide w+1=side v:=by have h:2≤side v:=sc.2.1;change side v-2+1+1=side v;omega
  have id_:D (gridSide w)=(side v)^2:=by rw [D,reg]
  have dist:|v-w|<1:=by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,v,edgeWidth] using near
  change (b:ℝ)*(side v:ℝ)^2≤v ∧ 2*v≤(side v:ℝ)^4 at sq
  have lo:(b:ℝ)*(side v:ℝ)^2<(w:ℝ)+1:=by linarith [sq.1,(abs_lt.mp dist).2]
  have hi:(w:ℝ)≤((side v:ℝ)^2)^2:=by
    have near_: (w:ℝ)≤2*v:=par.2.2.1
    nlinarith only [near_,sq.2]
  rw [id_]
  exact ⟨Nat.lt_succ_iff.mp (by exact_mod_cast lo),by exact_mod_cast hi⟩

end Paper7.DenseGridPrice.Physical
#print axioms Paper7.DenseGridPrice.Physical.square_bounds
#print axioms Paper7.DenseGridPrice.Physical.grid_side_growth
