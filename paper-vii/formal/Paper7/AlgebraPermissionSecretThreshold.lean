import Paper7.AlgebraPermissionSecretTour
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The actual finite factorial inequality for the hidden-cycle adversary,
including the manuscript's epsilon=10^-12 and rounded threshold. -/

namespace Paper7.PermissionSecretThreshold

open Finset CycleCompletion PermissionSecretTour
open scoped BigOperators Classical

theorem factorial_power (t : ℕ) : t^t ≤ 3^t * t.factorial := by
  have pos : (0:ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have H := (div_le_iff₀ pos).mp (Real.pow_div_factorial_le_exp (x:=(t:ℝ)) (by positivity) t)
  have cap : Real.exp (t:ℝ) ≤ (3:ℝ)^t := by
    rw [show (t:ℝ) = t*1 by simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  exact_mod_cast H.trans (mul_le_mul_of_nonneg_right cap pos.le)

theorem factorial_test {N b t : ℕ} (pos : 0 < t) (room : t < N) (budget : 3*b < t*(N-t)) :
    b.choose t * (N-t-1).factorial < (N-1).factorial := by
  have lim : b.choose t * t^t ≤ (3*b)^t := calc
    _ ≤ b.choose t * (3^t*t.factorial) := Nat.mul_le_mul_left _ (factorial_power t)
    _ = 3^t * b.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose];ring
    _ ≤ 3^t*b^t := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)
    _ = _ := (mul_pow ..).symm
  have strict := lim.trans_lt (Nat.pow_lt_pow_left budget pos.ne')
  rw [mul_pow,mul_comm (t^t)] at strict
  have binom := Nat.lt_of_mul_lt_mul_right strict
  have falling := Nat.pow_sub_le_descFactorial (N-1) t
  rw [show N-1+1=N by omega] at falling
  have q := Nat.mul_lt_mul_of_pos_left (binom.trans_le falling) (Nat.factorial_pos (N-1-t))
  rw [Nat.factorial_mul_descFactorial (by omega : t ≤ N-1)] at q
  simpa only [show N-t-1=N-1-t by omega,mul_comm (b.choose t)] using q

def scale : ℕ := 1000000000000
def threshold (N : ℕ) : ℕ := (16*N+scale-1)/scale

theorem printed {N b : ℕ} (many : 4 ≤ N) (cost : scale*b ≤ N*(N-1)) :
    0 < threshold N ∧ threshold N < N ∧
      b.choose (threshold N) * (N-threshold N-1).factorial < (N-1).factorial := by
  have ht : 0 < threshold N := by unfold threshold scale; omega
  have half : 2*threshold N ≤ N := by unfold threshold scale; omega
  have ge : 16*N≤scale*threshold N := by unfold threshold scale; omega
  have strict : 3*b < threshold N * (N-threshold N) := by
    have n : N≤2*(N-threshold N) := by omega
    have pay := Nat.mul_le_mul ge n
    have saved : 3*(N*(N-1)) < 8*N*N := by
      have h := Nat.mul_le_mul_left N (Nat.sub_le N 1)
      nlinarith [Nat.zero_lt_of_lt many]
    have less : (3*b)*scale < (threshold N*(N-threshold N))*scale := by
      nlinarith [Nat.mul_le_mul_left 3 cost]
    exact Nat.lt_of_mul_lt_mul_right less
  exact ⟨ht,by omega,factorial_test ht (by omega) strict⟩

theorem hidden {V : Type} [Fintype V] [DecidableEq V] (tree : Query (Arc V))
    (many : 4 ≤ Fintype.card V) (legal : fresh tree ∅)
    (reads : scale*tree.depth ≤ Fintype.card V*(Fintype.card V-1)) :
    ∃ z : Spanning V, successes tree z < threshold (Fintype.card V) :=
  exists_secret tree tree.depth _ le_rfl legal (printed many reads).2.1 (printed many reads).2.2

#print axioms factorial_test
#print axioms printed
#print axioms hidden

end Paper7.PermissionSecretThreshold
