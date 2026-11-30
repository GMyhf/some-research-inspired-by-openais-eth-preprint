import Paper7.CircuitOracleSquareRegime
import Paper7.ReductionPowerBudgets

/-! The user-specified superlogarithmic witness function of C6b.
A short canonical query has payload length below the ceiling square
root of the row length, even when its complete program code is long. -/

namespace Paper7.CircuitLanguages.Relativized.Stage.Thin
open Filter Asymptotics

def growth (w : ℕ→ℕ) (m : ℕ) := 2^(4*w ((m+2)^2))
def time (w : ℕ→ℕ) (n : ℕ) := 2^(w n/4)
def descriptions (n : ℕ) := Square.width n-1

structure Hypotheses (w : ℕ→ℕ) : Prop where
  positive : ∀n,0<w n
  mono : Monotone w
  logSmall : (fun n : ℕ => Real.log ((n:ℝ)+2)) =o[atTop] (fun n => (w n:ℝ))
  subpower : ∀ε : ℝ,0<ε → ∀ᶠn in atTop,(w (n^2):ℝ)≤(n:ℝ)^ε

theorem diverges (h : Hypotheses w) (a : ℕ) : ∀ᶠ n in atTop,a≤w n := by
  have grows := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop (2:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [grows.eventually_ge_atTop (a:ℝ),h.logSmall.bound (show (0:ℝ)<1 by norm_num)] with n bottom upper
  change (a:ℝ)≤Real.log ((n:ℝ)+2) at bottom
  have pos : 0≤Real.log ((n:ℝ)+2) := Real.log_nonneg (by have hn := Nat.cast_nonneg (α:=ℝ) n; linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg pos,Nat.abs_cast,one_mul] at upper
  exact_mod_cast bottom.trans upper

theorem polynomial (h : Hypotheses w) (K : ℕ) : ∀ᶠn in atTop,(n+2)^K≤time w n := by
  let c : ℝ := Real.log 2/(8*((K:ℝ)+1))
  have cp : 0<c := by dsimp [c]; positivity
  filter_upwards [h.logSmall.bound cp,diverges h 8] with n savings wide
  have nn : (0:ℝ)≤n := Nat.cast_nonneg _
  have pos : 0≤Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg pos,Nat.abs_cast] at savings
  have p := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have denom : (0:ℝ)<8*((K:ℝ)+1) := by positivity
  have mul : Real.log ((n:ℝ)+2)*(8*((K:ℝ)+1))≤Real.log 2*(w n:ℝ) := by
    apply (le_div_iff₀ denom).mp
    simpa only [c,div_mul_eq_mul_div] using savings
  have step : w n≤8*(w n/4) := by omega
  have step' : (w n:ℝ)≤8*((w n/4:ℕ):ℝ) := by exact_mod_cast step
  have cash := mul_le_mul_of_nonneg_left step' p.le
  have logIneq : (K:ℝ)*Real.log ((n:ℝ)+2)≤((w n/4:ℕ):ℝ)*Real.log 2 := by nlinarith only [mul,cash,pos]
  have expIneq := Real.exp_le_exp.mpr logIneq
  rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by linarith : (0:ℝ)<n+2),Real.exp_log (by norm_num : (0:ℝ)<2)] at expIneq
  exact_mod_cast expIneq

theorem width_le (h : Hypotheses w) : ∀ᶠn in atTop,w n≤n := by
  filter_upwards [h.subpower 1 (by norm_num),eventually_ge_atTop 1] with n small large
  have order := h.mono (show n≤n^2 by nlinarith only [large])
  rw [Real.rpow_one] at small
  exact order.trans (by exact_mod_cast small)

private theorem sixteen (n : ℕ) (large : 16≤n) : 16*n≤2^n := by
  induction n, large using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ 2 n]; omega

theorem bounds (P : Scheme) (h : Hypotheses w) (padding : ∀z,growth w z.length≤P.pad z) :
    ∀ᶠn in atTop,Bounds P n (w n) (descriptions n) (time w n) := by
  filter_upwards [diverges h 128,width_le h,polynomial h 2,eventually_ge_atTop 128] with n wide small cap large
  have timepos := Nat.two_pow_pos (w n/4)
  have rootpos : 0<Square.width n := by
    have v := (Square.size n).1
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at v
    simp at v
    omega
  have rootSmall : Square.width n+7≤n := by
    have d : 8≤n-7 := by omega
    have sq := Nat.mul_le_mul_left (n-7) d
    have dEq : n=n-7+7 := by omega
    have r := (Square.size n).2 (n-7) (by nlinarith only [sq,dEq,d])
    omega
  refine ⟨wide,(Nat.mul_le_mul_left 16 small).trans (sixteen n (by omega)),?_,timepos,
    Nat.pow_le_pow_right (by decide) (by omega),?_,?_⟩
  · change 128*(2^(Square.width n-1+1)-1)≤2^n
    rw [Nat.sub_add_cancel rootpos]
    have bound := Nat.mul_le_mul_left 128 (Nat.sub_le (2^Square.width n) 1)
    apply bound.trans
    change 2^7*2^Square.width n≤2^n
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro z cheap
    have cost := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((padding z).trans cheap)
    change 4*w ((z.length+2)^2)≤w n/4 at cost
    change z.length≤Square.width n-1
    by_contra! no
    have greater : Square.width n≤z.length+2 := by omega
    have nsmall := (Square.size n).1.trans (Nat.pow_le_pow_left greater 2)
    have gap := h.mono nsmall
    omega
  · apply Nat.le_trans _ cap
    nlinarith only [small,large]

end Paper7.CircuitLanguages.Relativized.Stage.Thin
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.polynomial
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.bounds
