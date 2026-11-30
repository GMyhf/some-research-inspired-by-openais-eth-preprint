import Paper7.RegionSquareFamily
/-! Uniform conversion of the sparse solver's real rate for b private
variables to the stated square-root rate in the total original width. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open CircuitBlocks.SparseCSP
def exponent (w:ℕ):ℝ:=Real.sqrt w/Real.sqrt (Real.logb 2 w)

theorem rate_bound (b k:ℕ) (large:2≤b):
    rate b (max 1 (k:ℝ))≤(3*max 1 (k:ℝ))*exponent (width b):=by
  let w:=width b;let a:=max 1 (k:ℝ);let u:ℝ:=b
  have a1:1≤a:=le_max_left ..;have a0:0<a:=by linarith
  have u2:2≤u:=by dsimp only [u];exact_mod_cast large
  have t:=width_le b
  have pair:b*b≤w:=Nat.le_add_right ..
  have b1:0<b:=by omega
  have bb:b≤b*b:=Nat.le_mul_of_pos_right _ b1
  have hi:w≤2*b*b:=by dsimp only [w,width];nlinarith only [t,bb]
  have realhi:(w:ℝ)≤2*u*u:=by dsimp only [u];exact_mod_cast hi
  have reallo:u*u≤(w:ℝ):=by dsimp only [u];exact_mod_cast pair
  have wpos:1<(w:ℝ):=by nlinarith [u2,reallo]
  have upos:0<u:=by linarith
  let L:=Real.logb 2 (2+u/a)
  have lpos:0<L:=Real.logb_pos (by norm_num) (by have:=div_nonneg upos.le a0.le;linarith)
  have lw:0<Real.logb 2 w:=Real.logb_pos (by norm_num) wpos
  have logb2:1≤Real.logb 2 u:=by
    have H:=Real.logb_le_logb_of_le (by norm_num:(1:ℝ)<2) (by norm_num:0<(2:ℝ)) u2
    simpa only [Real.logb_self_eq_one (by norm_num:(1:ℝ)<2)] using H
  have shift:=log_scale (div_nonneg upos.le a0.le) a1
  rw [show a*(u/a)=u by field_simp] at shift
  have before:=Real.logb_le_logb_of_le (by norm_num:(1:ℝ)<2) upos (show u≤2+u by linarith)
  have lg:Real.logb 2 u≤a*L:=before.trans shift
  have main:=Real.logb_le_logb_of_le (by norm_num:(1:ℝ)<2) (by linarith:0<(w:ℝ)) realhi
  rw [Real.logb_mul (by positivity) upos.ne',Real.logb_mul (by norm_num) upos.ne',
    Real.logb_self_eq_one (by norm_num:(1:ℝ)<2)] at main
  have bound:Real.logb 2 w≤(3*a)*L:=by linarith only [main,logb2,lg]
  have factor:1≤3*a:=by linarith
  have root:Real.sqrt (Real.logb 2 w)≤(3*a)*Real.sqrt L:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt lw.le,Real.sq_sqrt lpos.le]
    exact bound.trans (mul_le_mul_of_nonneg_right (by nlinarith only [factor,sq_nonneg (3*a-1)]) lpos.le)
  have bu:u≤Real.sqrt w:=(Real.le_sqrt upos.le (by positivity)).mpr (by simpa only [pow_two] using reallo)
  change u/Real.sqrt L≤(3*a)*(Real.sqrt w/Real.sqrt (Real.logb 2 w))
  rw [←mul_div_assoc,div_le_div_iff₀ (Real.sqrt_pos.mpr lpos) (Real.sqrt_pos.mpr lw)]
  calc u*Real.sqrt (Real.logb 2 w)≤u*((3*a)*Real.sqrt L):=mul_le_mul_of_nonneg_left root upos.le
       _≤Real.sqrt w*((3*a)*Real.sqrt L):=mul_le_mul_of_nonneg_right bu (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
       _=_:=by ring

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.rate_bound
