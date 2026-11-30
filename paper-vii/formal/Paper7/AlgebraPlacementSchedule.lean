import Paper7.AlgebraPlacementGrid
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The exact square-grid side schedule in E3, including its floor and
the exclusion of two colors inside the logarithm. -/

namespace Paper7.Placement.Schedule

open Filter Real
open scoped Topology

noncomputable def width (h : ℕ) := Real.logb 2 ((2:ℝ)^h-2)
noncomputable def denominator (h : ℕ) := (Real.logb 2 (2+width h))^(3/4:ℝ)
noncomputable def side (c : ℝ) (h : ℕ) := ⌊c*Real.sqrt (width h)/denominator h⌋₊

theorem effective_bounds (h : ℕ) (hh : 2≤h) : (h:ℝ)-1≤width h ∧ width h≤h := by
  have h₁ : 1≤h-1 := by omega
  have hpow : (2:ℝ)≤2^(h-1) := by
    calc (2:ℝ)=2^1 := (pow_one _).symm
      _≤_ := pow_le_pow_right₀ (by norm_num) h₁
  have he : (2:ℝ)^h=2^(h-1)*2 := by
    conv_lhs => rw [show h=h-1+1 by omega,pow_succ]
  have hlo : (2:ℝ)^(h-1)≤2^h-2 := by rw [he]; linarith
  have hp : 0<(2:ℝ)^h-2 := lt_of_lt_of_le (by positivity) hlo
  have hlog (n : ℕ) : Real.logb 2 ((2:ℝ)^n)=n := by
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
  have hleft := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hlo
  have hright := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp (by linarith : (2:ℝ)^h-2≤2^h)
  rw [hlog,Nat.cast_sub (by omega : 1≤h),Nat.cast_one] at hleft
  exact ⟨hleft,hright.trans_eq (hlog h)⟩

theorem width_atTop : Tendsto width atTop atTop := by
  apply tendsto_atTop_mono' (f₁:=fun n : ℕ => (n:ℝ)-1) atTop
  · exact (eventually_ge_atTop 2).mono fun n hn => (effective_bounds n hn).1
  · simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem denominator_atTop : Tendsto denominator atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_atTop_add_const_left atTop 2 width_atTop))

theorem denominator_slow : ∀ᶠh : ℕ in atTop,(denominator h)^8≤2*(width h) := by
  let u (h : ℕ) := 2+width h
  have ht : Tendsto u atTop atTop := tendsto_atTop_add_const_left atTop 2 width_atTop
  have he := (Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 6 one_ne_zero).comp ht
  filter_upwards [he.eventually_le_const (by norm_num : (0:ℝ)<1),width_atTop.eventually_ge_atTop 2] with h hh hW
  have hU : 0<u h := by dsimp [u]; linarith
  have hl : 0≤Real.logb 2 (u h) := Real.logb_nonneg (by norm_num) (by dsimp [u]; linarith)
  change ((Real.logb 2 (u h))^(3/4:ℝ))^8≤_
  rw [←Real.rpow_mul_natCast hl,show (3/4:ℝ)*(8:ℕ)=(6:ℕ) by norm_num,Real.rpow_natCast]
  change (Real.logb 2 (u h))^6/(1*u h+0)≤1 at hh
  rw [one_mul,add_zero,div_le_one hU] at hh
  exact hh.trans (by dsimp [u]; linarith)

private theorem floor_lower {c W D : ℝ} {h : ℕ} (hc : 0<c) (hw : 1≤W) (hD : 0<D)
    (hh : 1≤h) (hW : (h:ℝ)≤2*W) (hslow : D^8≤2*W) (hlarge : 1024≤c^8*W^2) :
    h≤⌊c*Real.sqrt W/D⌋₊^8 := by
  let F := c*Real.sqrt W/D
  have hW0 : 0≤W := by linarith
  have hg : Real.sqrt W^8=W^4 := by
    calc Real.sqrt W^8=(Real.sqrt W^2)^4 := by ring
      _=W^4 := congrArg (fun t : ℝ => t^4) (Real.sq_sqrt hW0)
  have hf : F^8=(c^8*W^4)/(D^8) := by dsimp [F]; rw [div_pow,mul_pow,hg]
  have hbig : 256*(h:ℝ)≤F^8 := by
    rw [hf,le_div_iff₀ (pow_pos hD 8)]
    calc
      _ ≤ 256*(2*W)*(2*W) := by gcongr
      _ = 1024*W^2 := by ring
      _ ≤ (c^8*W^2)*W^2 := by gcongr
      _ = _ := by ring
  have hF : 2≤F := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (show 0≤F by dsimp [F]; positivity)
    have : (1:ℝ)≤h := by exact_mod_cast hh
    norm_num; linarith
  have hl : F≤2*⌊F⌋₊ := by linarith [Nat.lt_floor_add_one F]
  have hp := pow_le_pow_left₀ (show 0≤F by linarith) hl 8
  rw [mul_pow] at hp; norm_num at hp
  exact_mod_cast (show (h:ℝ)≤(⌊F⌋₊:ℝ)^8 by linarith)

private theorem floor_upper {c W D : ℝ} {h b : ℕ} (hc : 0<c) (hW : 0≤W) (hD : 0<D)
    (hmax : W≤h) (hlarge : c*Real.sqrt b≤D) : b*⌊c*Real.sqrt W/D⌋₊^2≤h := by
  let F := c*Real.sqrt W/D
  have hF : 0≤F := by dsimp [F]; positivity
  have hFloor := Nat.floor_le hF
  have he : (b:ℝ)*F^2≤W := by
    have hh := pow_le_pow_left₀ (show 0≤c*Real.sqrt b by positivity) hlarge 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg b)] at hh
    dsimp [F]
    rw [div_pow,mul_pow,Real.sq_sqrt hW,←mul_div_assoc,div_le_iff₀ (pow_pos hD 2)]
    nlinarith [mul_le_mul_of_nonneg_right hh hW]
  exact_mod_cast (show (b:ℝ)*(⌊F⌋₊:ℝ)^2≤h from (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hFloor 2) (Nat.cast_nonneg b)).trans (he.trans hmax))

theorem eventual_parameters (c : ℝ) (hc : 0<c) (b : ℕ) :
    ∀ᶠh : ℕ in atTop, 4≤side c h ∧ h≤(side c h)^8 ∧ b*(side c h)^2≤h ∧ b≤h ∧ 0<h := by
  have hWbig := width_atTop.eventually_ge_atTop (1024/(c^8)+1)
  have hDbig := denominator_atTop.eventually_ge_atTop (c*Real.sqrt b+1)
  filter_upwards [hWbig,hDbig,denominator_slow,eventually_ge_atTop (max (4^8) b)] with h hW hD hslow hh
  have h4 : 4^8≤h := (le_max_left _ _).trans hh
  have hb : b≤h := (le_max_right _ _).trans hh
  have he := effective_bounds h (by omega)
  have h₁ : 1≤width h := by
    have ht : (2:ℝ)≤h := by exact_mod_cast (by omega : 2≤h)
    linarith [he.1]
  have hd₀ : 0<denominator h := by linarith [show 0≤c*Real.sqrt b by positivity]
  have hL : 1024≤c^8*(width h)^2 := by
    have ht : 1024/(c^8)≤width h := by linarith
    have hs := (div_le_iff₀ (pow_pos hc 8)).mp ht
    have hw : width h≤(width h)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hw (pow_pos hc 8).le]
  have hwh : (h:ℝ)≤2*width h := by linarith
  have hlow := floor_lower hc h₁ hd₀ (by omega : 1≤h) hwh hslow hL
  have hu := floor_upper hc (by linarith : 0≤width h) hd₀ he.2 (by linarith : c*Real.sqrt b≤denominator h)
  have hside : 4≤side c h := le_of_pow_le_pow_left₀ (by decide : 8≠0) (Nat.zero_le _) (h4.trans hlow)
  exact ⟨hside,hlow,hu,hb,by omega⟩

#print axioms effective_bounds
#print axioms denominator_slow
#print axioms eventual_parameters

end Paper7.Placement.Schedule
