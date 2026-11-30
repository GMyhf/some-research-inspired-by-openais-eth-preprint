import Paper7.ReductionLogComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Change from graph order to formula size, and absorb a polynomial
conversion fee in the original exp(c log²/loglog²) lower bound. -/
namespace Paper7.GraphExactThree
open Filter Asymptotics
open scoped Topology

noncomputable def rate (x : ℝ) := Real.log x ^2 / Real.log (Real.log x)^2

theorem reparameter {N M : ℝ} (k : ℕ) (positive : 0<N) (large : 1<Real.log N) (lo : N≤M) (hi : M≤N^k) :
    rate M≤(k:ℝ)^2*rate N := by
  have logN : 0<Real.log N := lt_trans zero_lt_one large
  have lower:=Real.log_le_log positive lo
  have upper:=Real.log_le_log (positive.trans_le lo) hi
  rw [Real.log_pow] at upper
  have llN:=Real.log_pos large
  have llM:=Real.log_le_log logN lower
  unfold rate
  calc
    _ ≤ (Real.log M)^2/Real.log (Real.log N)^2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos llN)
      exact pow_le_pow_left₀ llN.le llM 2
    _ ≤ ((k:ℝ)*Real.log N)^2/Real.log (Real.log N)^2 := by
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (logN.le.trans lower) upper 2) (sq_nonneg _)
    _ = _ := by ring

theorem absorption (c : ℝ) (positive : 0<c) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^d*Real.exp (c/2*rate N)≤Real.exp (c*rate N) := by
  have tends := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have o := (Real.isLittleO_pow_log_id_atTop (n:=2)).comp_tendsto tends
  have ε : 0<c/(2*((d:ℝ)+1)) := by positivity
  filter_upwards [o.bound ε,tends.eventually_gt_atTop 1,eventually_ge_atTop 1] with N small large pos
  change ‖Real.log (Real.log N)^2‖≤c/(2*((d:ℝ)+1))*‖Real.log N‖ at small
  change 1<Real.log N at large
  have logN : 0<Real.log N := lt_trans zero_lt_one large
  have lnln:=Real.log_pos large
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (Real.log (N:ℝ)))),abs_of_pos logN] at small
  have denom : 0<2*((d:ℝ)+1) := by positivity
  have sm : 2*((d:ℝ)+1)*Real.log (Real.log N)^2≤c*Real.log N := by
    calc
      _ ≤ (2*((d:ℝ)+1))*(c/(2*((d:ℝ)+1))*Real.log N) := mul_le_mul_of_nonneg_left small denom.le
      _ = c*Real.log N := by field_simp
  have want : (d:ℝ)*Real.log N≤c/2*rate N := by
    unfold rate
    rw [←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos lnln)]
    nlinarith only [mul_le_mul_of_nonneg_right sm logN.le,mul_nonneg logN.le (sq_nonneg (Real.log (Real.log N)))]
  have e : (N:ℝ)^d=Real.exp ((d:ℝ)*Real.log N) := by
    rw [←Real.log_pow,Real.exp_log (by exact_mod_cast Nat.pow_pos pos)]
  rw [e,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem transfer {M fee gates : ℕ→ℕ} (k d : ℕ) (hk : 0<k) (c : ℝ) (hc : 0<c)
    (size : ∀ᶠ n : ℕ in atTop,n≤M n ∧ M n≤n^k) (polynomial : ∀ᶠ n : ℕ in atTop,fee n≤n^d)
    (lower : ∀ᶠ n : ℕ in atTop,Real.exp (c*rate n)≤(fee n:ℝ)*gates n) :
    ∀ᶠ n : ℕ in atTop,Real.exp ((c/(2*(k:ℝ)^2))*rate (M n))≤gates n := by
  have tends:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [size,polynomial,lower,absorption c hc d,tends.eventually_gt_atTop 1,eventually_ge_atTop 1] with n sz fe lb absorb large pos
  have small : (n:ℝ)^d*Real.exp (c/2*rate n)≤(n:ℝ)^d*(gates n:ℝ) :=
    absorb.trans (lb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast fe) (by positivity)))
  have pp : 0<(n:ℝ)^d := by exact_mod_cast Nat.pow_pos pos
  have rate_ := reparameter (N:=(n:ℝ)) (M:=(M n:ℝ)) k (by exact_mod_cast pos) large (by exact_mod_cast sz.1) (by exact_mod_cast sz.2)
  have kk : 0<(k:ℝ)^2 := by positivity
  have comp : c/(2*(k:ℝ)^2)*rate (M n)≤c/2*rate n := by
    calc
      _ ≤ c/(2*(k:ℝ)^2)*((k:ℝ)^2*rate n) := mul_le_mul_of_nonneg_left rate_ (by positivity)
      _ = _ := by field_simp
  exact (Real.exp_le_exp.mpr comp).trans ((mul_le_mul_iff_right₀ pp).mp small)

end Paper7.GraphExactThree
#print axioms Paper7.GraphExactThree.transfer
