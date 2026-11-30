import Paper7.SynthesisSemanticCompiler
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Resource obstruction for one representation of the entire promised function. -/
noncomputable section
namespace Paper7.Synthesis.CostOrWidth
open Semantic Filter

/-- Both size requirements are applied to the same representation. -/
theorem logarithms {a b c S : ℝ} (n L w : ℕ)
    (small : S ≤ ((n:ℝ)+L+1)^a * (2:ℝ)^(b*w))
    (hard : (2:ℝ)^(c*n) ≤ S) :
    c*n ≤ a*Real.logb 2 ((n:ℝ)+L+1) + b*w := by
  have pos : 0 < (n:ℝ)+L+1 := by positivity
  have le := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) (hard.trans small)
  rw [Real.logb_mul (Real.rpow_pos_of_pos pos _).ne'
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos pos] at le
  simpa only [Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] using le

/-- The length bound is a worst-input trace bound. The semantic domain can
itself contain a promise because only equality of whole denotations is used. -/
theorem s3 {D A:Type*} (meaning:D→A) (size:D→ℕ) (f:A) (n L w:ℕ)
    {a b c:ℝ} (P:D) (sound:meaning P=f)
    (compile:(size P:ℝ) ≤ ((n:ℝ)+L+1)^a * (2:ℝ)^(b*w))
    (hard:∀d,meaning d=f→(2:ℝ)^(c*n)≤size d) :
    c*n ≤ a*Real.logb 2 ((n:ℝ)+L+1) + b*w :=
  logarithms n L w compile (hard P sound)

theorem length_log {n L T d:ℕ} (hn:1≤n) (trace:L≤(n+T+1)^d) :
    Real.logb 2 ((n:ℝ)+L+1)≤((d:ℝ)+2)*Real.logb 2 ((n:ℝ)+T+1) := by
  let H:=n+T+1
  have two:2≤H:=by dsimp [H];omega
  have one:1≤H:=by omega
  have ppos:1≤H^d:=Nat.one_le_pow _ _ one
  have a:H≤H^(d+1):=by rw [pow_succ];nlinarith
  have b:H^d≤H^(d+1):=by rw [pow_succ];nlinarith
  have size:n+L+1≤H^(d+2):=by
    have low:n+1≤H:=by dsimp [H];omega
    change L≤H^d at trace
    have mul:=Nat.mul_le_mul_left (H^(d+1)) two
    rw [show d+2=(d+1)+1 by omega,pow_succ]
    nlinarith
  have casted:((n:ℝ)+L+1)≤((n:ℝ)+T+1)^(d+2):=by exact_mod_cast size
  have le:=Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0<(n:ℝ)+L+1) casted
  rw [Real.logb_pow] at le
  simpa only [Nat.cast_add,Nat.cast_ofNat] using le

/-- The constant in the Omega bound is uniform in n, L, T, and w. -/
def rate (a b c:ℝ) (d:ℕ):=c/(a*((d:ℝ)+2)+b+1)
theorem rate_pos {a b c:ℝ} (d:ℕ) (ha:0≤a) (hb:0≤b) (hc:0<c):0<rate a b c d:=by
  unfold rate;positivity

theorem trace_or_width {n L T w d:ℕ} {a b c:ℝ} (hn:1≤n) (ha:0≤a) (hb:0≤b)
    (trace:L≤(n+T+1)^d)
    (cost:c*n≤a*Real.logb 2 ((n:ℝ)+L+1)+b*w) :
    rate a b c d*n≤Real.logb 2 ((n:ℝ)+T+1)+w := by
  let H:=Real.logb 2 ((n:ℝ)+T+1)
  have nn:0≤H:=Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (by positivity : 0 ≤ (n:ℝ) + T))
  have len:=mul_le_mul_of_nonneg_left (length_log hn trace) ha
  have wx:0≤(w:ℝ):=by positivity
  have ad:0≤a*((d:ℝ)+2):=by positivity
  have denom:0<a*((d:ℝ)+2)+b+1:=by positivity
  have sides:c*n≤(H+w)*(a*((d:ℝ)+2)+b+1):=by
    change a*Real.logb 2 ((n:ℝ)+L+1) ≤ a*(((d:ℝ)+2)*H) at len
    nlinarith [mul_nonneg nn hb,mul_nonneg ad wx]
  simpa only [rate,div_mul_eq_mul_div] using (div_le_iff₀ denom).mpr sides

theorem eventually_linear {a b c:ℝ} (ha:0≤a) (hb:0≤b) (hc:0<c) (d:ℕ)
    (T w L:ℕ→ℕ) (trace:∀ᶠn in atTop,L n≤(n+T n+1)^d)
    (cost:∀ᶠn:ℕ in atTop,c*n≤a*Real.logb 2 ((n:ℝ)+L n+1)+b*w n):
    ∃k:ℝ,0<k ∧ ∀ᶠn:ℕ in atTop,k*n≤Real.logb 2 ((n:ℝ)+T n+1)+w n:=by
  refine ⟨rate a b c d,rate_pos d ha hb hc,?_⟩
  filter_upwards [eventually_ge_atTop 1,trace,cost] with n hn ht hi
  exact trace_or_width hn ha hb ht hi

end Paper7.Synthesis.CostOrWidth
#print axioms Paper7.Synthesis.CostOrWidth.s3
#print axioms Paper7.Synthesis.CostOrWidth.eventually_linear
