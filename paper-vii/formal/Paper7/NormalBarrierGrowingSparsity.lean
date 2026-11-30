import Paper7.ReductionPolynomialOverhead
import Paper7.ReductionPolynomialSize

/-! Growing t is measured against the original witness width. Every
fixed polynomial in w+t preserves 2^{o(w)}, with the epsilon
quantifiers unchanged and no bounded-t hypothesis. -/
namespace Paper7.NormalBarrier.Isolation.GrowingSparsity
open ReductionCalls ReductionLanguages

theorem constant (C : ℕ) : SmallLog (fun _=>C) :=
  constant_small (Real.log ((C:ℝ)+1))

theorem add {f g : ℕ→ℕ} (a : SmallLog f) (b : SmallLog g) : SmallLog (fun n=>f n+g n) := by
  simpa only [Nat.mul_one] using sum_calls_small a b (constant 1)

theorem mul {f g : ℕ→ℕ} (a : SmallLog f) (b : SmallLog g) : SmallLog (fun n=>f n*g n) := by
  simpa only [Nat.zero_add] using sum_calls_small (constant 0) a b

theorem pow {f : ℕ→ℕ} (a : SmallLog f) (k : ℕ) : SmallLog (fun n=>f n^k) := by
  induction k with
  | zero=>simpa only [pow_zero] using constant 1
  | succ k ih=>simpa only [pow_succ] using mul ih a

theorem polynomial {t : ℕ→ℕ} (small : Subexponential t)
    (overhead : ℕ→ℕ) (bound : PolyBound overhead) :
    Subexponential (fun w=>overhead (t w)) := by
  obtain ⟨A,d,price⟩:=bound
  have base:SmallLog t:=(smallLog_iff_subexponential t).mpr small
  have total:=mul (constant A) (pow (add base (constant 1)) d)
  exact (smallLog_iff_subexponential _).mp
    (actual_cost_small (constant 0) (constant 1) total (fun w=>by
      simpa only [Nat.one_mul,Nat.zero_add] using price (t w)))

theorem width_and_sparsity {t : ℕ→ℕ} (small : Subexponential t)
    (overhead : ℕ→ℕ) (bound : PolyBound overhead) :
    Subexponential (fun w=>overhead (w+t w)) := by
  have base:SmallLog t:=(smallLog_iff_subexponential t).mpr small
  exact polynomial ((smallLog_iff_subexponential _).mp (add log_length_small base)) overhead bound

end Paper7.NormalBarrier.Isolation.GrowingSparsity
#print axioms Paper7.NormalBarrier.Isolation.GrowingSparsity.polynomial
#print axioms Paper7.NormalBarrier.Isolation.GrowingSparsity.width_and_sparsity
