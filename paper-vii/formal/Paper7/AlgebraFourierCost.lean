import Paper7.AlgebraFourierWords
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Pi.Bounds

namespace Paper7.FourierGroup

open scoped Real

noncomputable def eta (m : ℕ) : ℝ := 1-((2:ℝ)^m)⁻¹

theorem eta_half {m : ℕ} (hm : 0<m) : 1/2≤eta m := by
  have h2 : (2:ℝ)≤2^m := by
    calc (2:ℝ)=2^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm
  have hi := (inv_le_inv₀ (show 0<(2:ℝ)^m by positivity) (by norm_num : (0:ℝ)<2)).mpr h2
  dsimp [eta]; linarith

theorem real_good_card {r : ℕ} (j : ℕ) (l : Fin r→ℕ) :
    ((goodRows (j+1) l).card:ℝ)=(2:ℝ)^(∑i,l i)*eta (multiplicity (j+1) l) := by
  let m := multiplicity (j+1) l
  have hm : 1≤(2:ℕ)^m := Nat.one_le_two_pow
  have he := congrArg ((↑) : ℕ→ℝ) (good_card j l)
  rw [group_card] at he
  change ((↑((goodRows (j+1) l).card*2^m):ℝ))=↑((2^(∑i,l i):ℕ)*(2^m-1)) at he
  simp only [Nat.cast_mul,Nat.cast_sub hm,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at he
  change ((goodRows (j+1) l).card:ℝ)=(2:ℝ)^(∑i,l i)*(1-((2:ℝ)^m)⁻¹)
  apply mul_right_cancel₀ (show (2:ℝ)^m≠0 by positivity)
  calc
    _ = _ := he
    _ = _ := by field_simp

theorem remove_mass {A G c ε : ℝ} {C : ℕ} (ha : 0<A) (hg : 0<G) (hc : 0≤c) (hε : ε<1/2)
    (hm : (1-2*ε)*(A*(G*c))≤Real.sqrt (G*(2:ℝ)^C*A*G)) :
    A*((1-2*ε)*c)^2≤(2:ℝ)^C := by
  have hl : 0≤1-2*ε := by linarith
  have hsq := (Real.le_sqrt (mul_nonneg hl (by positivity)) (by positivity)).mp hm
  apply (mul_le_mul_iff_left₀ (show 0<G*G*A by positivity)).mp
  convert hsq using 1 <;> ring

theorem logarithmic {L m C : ℕ} {ε c : ℝ} (hm : 0<m) (hε : ε<1/2) (hc : 0<c)
    (he : (2:ℝ)^L*eta m*((1-2*ε)*c)^2≤(2:ℝ)^C) :
    (L:ℝ)+Real.logb 2 (eta m)+2*Real.logb 2 ((1-2*ε)*c)≤C := by
  have hη : 0<eta m := by linarith [eta_half hm]
  have hp : 0<(1-2*ε)*c := mul_pos (by linarith) hc
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) he
  rw [Real.logb_mul (mul_ne_zero (by positivity) hη.ne') (pow_ne_zero _ hp.ne'),
    Real.logb_mul (by positivity) hη.ne',Real.logb_pow,Real.logb_pow,Real.logb_pow] at hh
  simpa [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using hh

theorem within_five {L m C : ℕ} {c : ℝ} (hm : 0<m) (hc : 2/π≤c)
    (he : (2:ℝ)^L*eta m*((1-2*(1/3:ℝ))*c)^2≤(2:ℝ)^C) : L≤C+5 := by
  have hp : 3/5≤c := by
    apply le_trans _ hc
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_lt_d2]
  have hk : (1/64:ℝ)<eta m*((1-2*(1/3:ℝ))*c)^2 := by
    calc (1/64:ℝ) < (1/2)*(1/5)^2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith [eta_half hm]
  have hstrict : (2:ℝ)^L/64<2^C := by
    calc (2:ℝ)^L/64 < (2:ℝ)^L*(eta m*((1-2*(1/3:ℝ))*c)^2) := by
          simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hk (show 0<(2:ℝ)^L by positivity)
      _ ≤ _ := by simpa [mul_assoc] using he
  by_contra! hn
  have hpow : (2:ℝ)^(C+6)≤2^L := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at hpow
  norm_num only [Nat.reducePow,OfNat.ofNat] at hpow
  linarith

#print axioms real_good_card
#print axioms remove_mass
#print axioms logarithmic
#print axioms within_five

end Paper7.FourierGroup
