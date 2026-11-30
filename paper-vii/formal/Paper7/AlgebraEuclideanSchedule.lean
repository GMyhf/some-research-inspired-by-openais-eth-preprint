import Paper7.AlgebraBalancedObstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Explicit constants for the floor, Gaussian and entropy logarithms of the
square-grid schedule. `w` is the actual base-two edge-alphabet width. -/

namespace Paper7.BalancedFactors.Square

open Real Filter EuclideanCuts
open scoped Topology

noncomputable def logarithm (w : ℝ) := Real.logb 2 (2+w)
noncomputable def divisor (w : ℝ) := (logarithm w)^(3/4:ℝ)
noncomputable def tentative (w : ℝ) := Real.sqrt w/(16*divisor w)
noncomputable def side (w : ℝ) := ⌊tentative w⌋₊
noncomputable def rate (w : ℝ) := w^(5/4:ℝ)/(logarithm w)^(3/8:ℝ)

private theorem log_one {w : ℝ} (hw : 0≤w) : 1≤logarithm w := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) (by linarith : 2≤2+w)
  simpa [logarithm] using h

private theorem divisor_square {w : ℝ} (hw : 0≤w) : (divisor w)^2=logarithm w*Real.sqrt (logarithm w) := by
  have h := (show (0:ℝ)≤1 from by norm_num).trans (log_one hw)
  rw [divisor,← Real.rpow_mul_natCast h,Real.sqrt_eq_rpow]
  calc (logarithm w)^((3/4:ℝ)*((2:ℕ):ℝ)) = (logarithm w)^((1:ℝ)+1/2) := by norm_num
       _ = _ := by rw [Real.rpow_add (by linarith [log_one hw] : 0<logarithm w),Real.rpow_one]

/-- The exact finite size condition (7) follows from the Gaussian upper bound
for every floor side bounded by the chosen schedule. -/
theorem sufficient_scale {w m b δ : ℝ} (hw : 16*Real.exp 1≤w) (hm : 0<m) (hb : 1≤b)
    (hδ : 0≤δ) (gauss : δ≤2*Real.sqrt (Real.pi*Real.log (2*m)))
    (mgrid : m≤2*(side w:ℝ)^2) : 4*m*δ*Real.logb 2 (8*Real.exp 1*m/b) ≤w := by
  have hw1 : 1≤w := by linarith [Real.one_le_exp (by norm_num : (0:ℝ)≤1)]
  have hw0 : 0≤w := by linarith
  let L := logarithm w
  let D := divisor w
  have hL : 1≤L := log_one hw0
  have hD : 1≤D := Real.one_le_rpow hL (by norm_num)
  have hD0 : 0<D := by linarith
  have hside : (side w:ℝ)≤Real.sqrt w/(16*D) := Nat.floor_le (by apply div_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hsprod := (le_div_iff₀ (by positivity : 0<16*D)).mp hside
  have hsd : (side w:ℝ)≤Real.sqrt w := by
    have tt := mul_le_mul_of_nonneg_left hD (by positivity : 0≤(side w:ℝ))
    nlinarith [(Nat.cast_nonneg (side w) : (0:ℝ)≤side w)]
  have hss := (sq_le_sq₀ (Nat.cast_nonneg (side w) : 0≤(side w:ℝ)) (Real.sqrt_nonneg w)).mpr hsd
  rw [Real.sq_sqrt hw0] at hss
  have hm2 : m≤2*w := by linarith
  have hb0 : 0<b := by linarith
  have ha : 0<8*Real.exp 1*m/b := by positivity
  have hang : 8*Real.exp 1*m/b≤(2+w)^2 := by
    calc
      _ ≤ 8*Real.exp 1*m := div_le_self (by positivity) hb
      _ ≤ 8*Real.exp 1*(2*w) := by gcongr
      _ ≤ w^2 := by nlinarith [mul_le_mul_of_nonneg_right hw hw0]
      _ ≤ _ := by nlinarith
  have hlog : Real.logb 2 (8*Real.exp 1*m/b)≤2*L := by
    apply (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) ha hang).trans_eq
    simp [Real.logb_pow,L,logarithm]
  have hln : Real.log (2*m)≤2*L := by
    have hh := Real.log_le_log (by positivity : 0<2*m) (by nlinarith [sq_nonneg w] : 2*m≤(2+w)^2)
    rw [Real.log_pow] at hh
    have hl2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hLL : Real.log (2+w)=L*Real.log 2 := by
      dsimp only [L,logarithm,Real.logb]; field_simp
    rw [hLL] at hh
    norm_num at hh
    nlinarith [mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤L)]
  have hp : δ≤8*Real.sqrt L := by
    apply gauss.trans
    have hp := (mul_le_mul_of_nonneg_left hln Real.pi_pos.le).trans (show Real.pi*(2*L)≤16*L by
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by linarith : 0≤2*L)])
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) (by norm_num : (0:ℝ)≤2)).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤16),show Real.sqrt 16=4 by
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]; ring
  have hsq := (sq_le_sq₀ (by positivity : 0≤(side w:ℝ)*(16*D)) (Real.sqrt_nonneg w)).mpr hsprod
  rw [Real.sq_sqrt hw0] at hsq
  have hd2 : D^2=L*Real.sqrt L := divisor_square hw0
  calc
    _ ≤ 4*m*δ*(2*L) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 4*(2*(side w:ℝ)^2)*(8*Real.sqrt L)*(2*L) := by gcongr
    _ = 128*(side w:ℝ)^2*D^2 := by rw [hd2]; ring
    _ ≤ _ := by nlinarith [sq_nonneg ((side w:ℝ)*D)]

/-- Floors and logarithmic powers on the source schedule have actual two-sided
bounds for all sufficiently large real edge widths. -/
theorem eventual_side : ∀ᶠw : ℝ in atTop, 128≤w ∧ 2≤side w ∧
    Real.sqrt w/(32*divisor w) ≤ (side w:ℝ) := by
  let t (w : ℝ) := 2+w
  have ht : Tendsto t atTop atTop := tendsto_atTop_add_const_left atTop 2 tendsto_id
  have he := (Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 6 one_ne_zero).comp ht
  filter_upwards [he.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (2*32^8:ℝ)] with w hh hw
  have hw128 : 128≤w := by norm_num at hw; linarith
  have hw0 : 0≤w := by linarith
  have hL : 0≤logarithm w := le_trans (by norm_num) (log_one hw0)
  have hD : 0<divisor w := Real.rpow_pos_of_pos (by linarith [log_one hw0] : 0<logarithm w) _
  have hpower : (divisor w)^8≤2*w := by
    change (Real.logb 2 (2+w))^6/(1*(2+w)+0)≤1 at hh
    rw [one_mul,add_zero,div_le_one (by linarith)] at hh
    rw [divisor,←Real.rpow_mul_natCast hL,show (3/4:ℝ)*(8:ℕ)=(6:ℕ) by norm_num,Real.rpow_natCast]
    unfold logarithm; linarith
  have sq4 : (Real.sqrt w)^8=w^4 := by
    calc _=((Real.sqrt w)^2)^4 := by ring
         _=_ := by rw [Real.sq_sqrt hw0]
  have bound : 32*divisor w≤Real.sqrt w := by
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) (Real.sqrt_nonneg _)
    rw [mul_pow,sq4]
    have hp : (32:ℝ)^8*(divisor w)^8≤32^8*(2*w) := mul_le_mul_of_nonneg_left hpower (by norm_num)
    calc _ ≤ _ := hp
         _ ≤ w^2 := by nlinarith [mul_le_mul_of_nonneg_right hw hw0]
         _ ≤ _ := by nlinarith [sq_nonneg (w^2-1),sq_nonneg w]
  have big : 2≤tentative w := (le_div_iff₀ (by positivity : 0<16*divisor w)).mpr (by linarith)
  have lo : 2≤side w := Nat.le_floor (by exact_mod_cast big)
  have up := Nat.lt_floor_add_one (tentative w)
  change tentative w<(side w:ℝ)+1 at up
  have r2 : (2:ℝ)≤side w := by exact_mod_cast lo
  refine ⟨hw128,lo,?_⟩
  have hh : Real.sqrt w/(32*divisor w)=tentative w/2 := by unfold tentative; ring
  rw [hh]; linarith

/-- Explicit constant for the extracted `5/4` exponent and `3/8` logarithm. -/
theorem rate_lower {w : ℝ} (hw : 128≤w) (hs : Real.sqrt w/(32*divisor w)≤(side w:ℝ))
    (b : ℕ) (hb : side w≤3*b) (s : ℕ) (rank : w*Real.sqrt b/2<logDim (3*s+1))
    (hside : (32:ℝ)≤Real.sqrt w/divisor w) : rate w/64 ≤ logDim (s+1) := by
  have hw0 : 0<w := by linarith
  have hL : 0<logarithm w := by linarith [log_one hw0.le]
  have hD : 0<divisor w := Real.rpow_pos_of_pos hL _
  let a := w^(1/4:ℝ)/(logarithm w)^(3/8:ℝ)
  have ha : 0≤a := by dsimp [a]; positivity
  have hA : a^2=Real.sqrt w/divisor w := by
    rw [show a=w^(1/4:ℝ)/(logarithm w)^(3/8:ℝ) from rfl,div_pow,←Real.rpow_mul_natCast hw0.le,
      ←Real.rpow_mul_natCast hL.le,Real.sqrt_eq_rpow,divisor]; norm_num
  have tb : (side w:ℝ)≤3*b := by exact_mod_cast hb
  have ql : a^2/32≤(side w:ℝ) := by convert hs using 1; rw [hA]; ring
  have ab : a≤16*Real.sqrt b := by
    apply le_of_not_gt; intro hn
    have hh := (sq_lt_sq₀ (by positivity : 0≤16*Real.sqrt b) ha).mpr hn
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg b)] at hh
    nlinarith
  have hRate : rate w=w*a := by
    dsimp [rate,a]; rw [mul_div_assoc']; congr 1
    calc w^(5/4:ℝ)=w^(1+(1/4:ℝ)) := by norm_num
         _=w*w^(1/4:ℝ) := by rw [Real.rpow_add hw0,Real.rpow_one]
  have hbig : 128≤rate w := by
    have h1 : 1≤a := by rw [←hA] at hside; nlinarith [sq_nonneg (a-1)]
    rw [hRate]; nlinarith [mul_le_mul_of_nonneg_left h1 hw0.le]
  have logRel : logDim (3*s+1)≤2+logDim (s+1) := by
    have HH : (0:ℝ)<(3*s+1:ℕ) := by positivity
    have HN : ((3*s+1:ℕ):ℝ)≤4*((s+1:ℕ):ℝ) := by push_cast; linarith
    apply (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) HH HN).trans_eq
    rw [Real.logb_mul (by norm_num) (by positivity)]
    change _=2+Real.logb 2 _
    congr 1
    rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]; norm_num
  have hh := mul_le_mul_of_nonneg_left ab hw0.le
  linarith [hRate]

#print axioms sufficient_scale
#print axioms eventual_side
#print axioms rate_lower

end Paper7.BalancedFactors.Square
