import Paper7.ReductionLogBudgets
import Paper7.ReductionPolynomialScale

/-! The displayed 2^{o(N)} statement is expressed by its full epsilon
quantifier, with the same original natural input length N throughout. -/

namespace Paper7.ReductionCalls
open Filter Asymptotics

def Subexponential (f : ℕ→ℕ) : Prop :=
  ∀ε : ℝ,0<ε→∀ᶠN in atTop,(f N:ℝ)+1≤(2:ℝ)^(ε*N)

theorem smallLog_iff_subexponential (f : ℕ→ℕ) : SmallLog f↔Subexponential f := by
  have positive:0<Real.log 2:=Real.log_pos (by norm_num)
  have nonneg (N : ℕ) : 0≤Real.log ((f N:ℝ)+1):=Real.log_nonneg (by
    have t:0≤(f N:ℝ):=Nat.cast_nonneg _;linarith)
  constructor
  · intro h ε he
    filter_upwards [h.bound (mul_pos he positive)] with N bound
    have n:0≤(N:ℝ):=Nat.cast_nonneg N
    simp only [Real.norm_eq_abs,abs_of_nonneg (nonneg N),abs_of_nonneg n] at bound
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)).mp
    rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]
    nlinarith
  · intro h
    apply IsLittleO.of_bound
    intro ε he
    filter_upwards [h (ε/Real.log 2) (div_pos he positive)] with N bound
    have n:0≤(N:ℝ):=Nat.cast_nonneg N
    have logged:=Real.log_le_log (by positivity : 0<(f N:ℝ)+1) bound
    rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at logged
    have scale:(ε/Real.log 2*(N:ℝ))*Real.log 2=ε*N:=by field_simp
    rw [scale] at logged
    simpa only [Real.norm_eq_abs,abs_of_nonneg (nonneg N),abs_of_nonneg n] using logged

theorem adaptive_subexponential {R q B cost : ℕ→ℕ}
    (localBound : SmallLog R) (count : SmallLog q) (oneCall : SmallLog B)
    (bound : ∀N,cost N≤R N+q N*B N) : Subexponential cost :=
  (smallLog_iff_subexponential cost).mp (actual_cost_small localBound count oneCall bound)

#print axioms smallLog_iff_subexponential
#print axioms adaptive_subexponential
end Paper7.ReductionCalls
