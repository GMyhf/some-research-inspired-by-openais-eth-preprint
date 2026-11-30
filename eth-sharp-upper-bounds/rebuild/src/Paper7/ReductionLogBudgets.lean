import Paper7.ReductionAdaptiveCalls
import Paper7.ReductionCallPaths
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-! Logarithmic budgets on original input lengths. Actual call counts
and acquisition costs enter the estimate before the asymptotic step. -/

namespace Paper7.ReductionCalls
open Filter Asymptotics

theorem sum_product_bound (R q B : ℕ) : R+q*B+1≤(R+1)*(q+1)*(B+1) := by
  calc
    R+q*B+1≤R+q*B+1+(R*q*B+R*q+R*B+q+B):=Nat.le_add_right _ _
    _=(R+1)*(q+1)*(B+1):=by ring

theorem log_calls (R q B : ℕ) :
    Real.log ((R+q*B:ℕ)+1)≤Real.log ((R:ℝ)+1)+Real.log ((q:ℝ)+1)+Real.log ((B:ℝ)+1) := by
  have bound:((R+q*B:ℕ):ℝ)+1≤((R:ℝ)+1)*((q:ℝ)+1)*((B:ℝ)+1):=by
    exact_mod_cast sum_product_bound R q B
  have h:=Real.log_le_log (by positivity) bound
  simpa only [Real.log_mul (by positivity : ((R:ℝ)+1)*((q:ℝ)+1)≠0) (by positivity : (B:ℝ)+1≠0),
    Real.log_mul (by positivity : (R:ℝ)+1≠0) (by positivity : (q:ℝ)+1≠0)] using h

theorem path_log (t : Tree) (valid : Valid t) :
    Real.log ((work t:ℝ)+1)/Real.log 2≤budget t := by
  have bound:(work t:ℝ)+1≤(2:ℝ)^(budget t):=by exact_mod_cast exponential t valid
  have h:=Real.log_le_log (by positivity) bound
  rw [Real.log_pow] at h
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr h

def SmallLog (f : ℕ→ℕ) : Prop :=
  (fun N=>Real.log ((f N:ℝ)+1)) =o[atTop] (fun N=>(N:ℝ))

theorem sum_calls_small {R q B : ℕ→ℕ} (localBound : SmallLog R)
    (count : SmallLog q) (oneCall : SmallLog B) :
    SmallLog (fun N=>R N+q N*B N) := by
  apply IsLittleO.of_bound
  intro ε positive
  have third:0<ε/3:=by positivity
  filter_upwards [localBound.bound third,count.bound third,oneCall.bound third] with N a b c
  have n:0≤(N:ℝ):=Nat.cast_nonneg N
  have logs (f : ℕ→ℕ) : 0≤Real.log ((f N:ℝ)+1):=
    Real.log_nonneg (by have t:0≤(f N:ℝ):=Nat.cast_nonneg _;linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg n,abs_of_nonneg (logs R),
    abs_of_nonneg (logs q),abs_of_nonneg (logs B)] at a b c
  have h:=log_calls (R N) (q N) (B N)
  simp only [Real.norm_eq_abs,abs_of_nonneg n,abs_of_nonneg (logs (fun N=>R N+q N*B N))]
  linarith

theorem actual_cost_small {R q B cost : ℕ→ℕ} (localBound : SmallLog R)
    (count : SmallLog q) (oneCall : SmallLog B) (bound : ∀N,cost N≤R N+q N*B N) : SmallLog cost := by
  have whole:=sum_calls_small localBound count oneCall
  apply IsLittleO.of_bound
  intro ε positive
  filter_upwards [whole.bound positive] with N h
  have nonneg:0≤Real.log ((cost N:ℝ)+1):=Real.log_nonneg (by
    have t:0≤(cost N:ℝ):=Nat.cast_nonneg _;linarith)
  have large:0≤Real.log ((R N+q N*B N:ℕ)+1):=Real.log_nonneg (by
    have t:0≤((R N+q N*B N:ℕ):ℝ):=Nat.cast_nonneg _;linarith)
  have compare:=Real.log_le_log (by positivity : 0<(cost N:ℝ)+1)
    (show (cost N:ℝ)+1≤((R N+q N*B N:ℕ):ℝ)+1 by exact_mod_cast Nat.add_le_add_right (bound N) 1)
  simp only [Real.norm_eq_abs,abs_of_nonneg large] at h
  simpa only [Real.norm_eq_abs,abs_of_nonneg nonneg] using compare.trans h

#print axioms log_calls
#print axioms path_log
#print axioms sum_calls_small
#print axioms actual_cost_small
end Paper7.ReductionCalls
