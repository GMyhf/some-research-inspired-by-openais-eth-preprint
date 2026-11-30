import Paper7.CircuitOracleGatePrinterCost
import Paper7.ReductionPowerBudgets

/-! Reserve a fixed fraction of the real row clock for polynomial
file construction and for the solver's explicit file-size factor.
The solver exponent can be any real little-o function of free width. -/
namespace Paper7.CircuitLanguages.Relativized.Gates.Lower
open Filter Asymptotics ReductionLanguages

def logSmall (w : ℕ→ℕ) := (fun n : ℕ=>Real.log ((n:ℝ)+1)) =o[atTop] (fun n=>(w n:ℝ))

theorem fraction (w P : ℕ→ℕ) (poly : PolyBound P) (small : logSmall w)
    (large : ∀ᶠn in atTop,32≤w n) : ∀ᶠn in atTop,P n≤2^(w n/16) := by
  obtain ⟨c,d,price⟩ := poly
  let K := d+1
  let e : ℝ := Real.log 2/(32*((K:ℝ)+1))
  have ep : 0<e := by dsimp [e];positivity
  filter_upwards [small.bound ep,large,eventually_ge_atTop c] with n saved room coef
  have lnpos : 0≤Real.log ((n:ℝ)+1) := Real.log_nonneg (by have h:=Nat.cast_nonneg (α:=ℝ) n;linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg lnpos,Nat.abs_cast] at saved
  have lg := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have denom : (0:ℝ)<32*((K:ℝ)+1) := by positivity
  have cash : Real.log ((n:ℝ)+1)*(32*((K:ℝ)+1))≤Real.log 2*(w n:ℝ) := by
    apply (le_div_iff₀ denom).mp
    simpa only [e,div_mul_eq_mul_div] using saved
  have allot : w n≤32*(w n/16) := by omega
  have cast : (w n:ℝ)≤32*((w n/16:ℕ):ℝ) := by exact_mod_cast allot
  have charge := mul_le_mul_of_nonneg_left cast lg.le
  have value : (K:ℝ)*Real.log ((n:ℝ)+1)≤((w n/16:ℕ):ℝ)*Real.log 2 := by nlinarith only [cash,charge,lnpos]
  have power := Real.exp_le_exp.mpr value
  rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity : 0<(n:ℝ)+1),Real.exp_log (by norm_num : (0:ℝ)<2)] at power
  have p : (n+1)^K≤2^(w n/16) := by exact_mod_cast power
  refine (price n).trans ((Nat.mul_le_mul_right _ (show c≤n+1 by omega)).trans ?_)
  rw [Nat.mul_comm (n+1),←pow_succ]
  exact p

theorem total {w F P S : ℕ→ℕ} {rate : ℕ→ℝ}
    (prepare : PolyBound P) (file : PolyBound S) (small : logSmall w)
    (wide : ∀ᶠn in atTop,32≤w n) (sub : (fun n=>rate (w n)) =o[atTop] (fun n=>(w n:ℝ)))
    (solver : ∀ᶠn in atTop,(F n:ℝ)≤(S n:ℝ)*(2:ℝ)^(rate (w n))) :
    ∀ᶠn in atTop,P n+1+F n≤2^(w n/4) := by
  have tiny : (0:ℝ)<1/32 := by norm_num
  filter_upwards [fraction w _ (prepare.add (PolyBound.constant 1)) small wide,
    fraction w S file small wide,sub.bound tiny,wide,solver] with n overhead factor gap room fast
  have r : rate (w n)≤((w n/16:ℕ):ℝ) := by
    have wle : w n≤32*(w n/16) := by omega
    have cast : (w n:ℝ)≤32*((w n/16:ℕ):ℝ) := by exact_mod_cast wle
    simp only [Real.norm_eq_abs,Nat.abs_cast] at gap
    linarith [le_abs_self (rate (w n))]
  have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) r
  rw [Real.rpow_natCast] at e
  have fc : (S n:ℝ)≤(2:ℝ)^(w n/16) := by exact_mod_cast factor
  have f : (F n:ℝ)≤(2:ℝ)^(w n/16+w n/16) := by
    rw [pow_add];exact fast.trans (mul_le_mul fc e (Real.rpow_nonneg (by norm_num) _) (by positivity))
  have fit : F n≤2^(w n/16+w n/16) := by exact_mod_cast f
  change P n+1≤2^(w n/16) at overhead
  have bigger : 2^(w n/16)≤(2:ℕ)^(w n/16+w n/16) := Nat.pow_le_pow_right (by decide) (by omega)
  have combined : P n+1+F n≤2^(w n/16+w n/16+1) := by rw [pow_succ];omega
  exact combined.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem square_log : logSmall Stage.Square.width := by
  apply (log_length_power (1/2) (by norm_num)).trans_isBigO
  apply IsBigO.of_bound 1
  apply Eventually.of_forall
  intro n
  have low : (n:ℝ)^(1/2:ℝ)≤(Stage.Square.width n:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,by exact_mod_cast (Stage.Square.size n).1⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),Nat.abs_cast,one_mul] using low

theorem thin_log {w : ℕ→ℕ} (H : Stage.Thin.Hypotheses w) : logSmall w := by
  apply nonnegative_part H.logSmall
  · exact Eventually.of_forall (fun n=>Real.log_nonneg (by have h:=Nat.cast_nonneg (α:=ℝ) n;linarith))
  · exact Eventually.of_forall (fun n=>Real.log_le_log (by positivity) (by linarith))

end Paper7.CircuitLanguages.Relativized.Gates.Lower
#print axioms Paper7.CircuitLanguages.Relativized.Gates.Lower.total
