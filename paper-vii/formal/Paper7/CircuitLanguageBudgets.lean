import Paper7.CircuitLanguageRoot
import Paper7.CircuitSparseQuerySize
import Paper7.ReductionPowerBudgets

/-! Original-length budgets for all input-specific sparse questions.
The weak solver is chosen once per short language. Small input lengths
are absorbed by an explicit constant envelope; no monotonicity of its
running time is used. -/

namespace Paper7.CircuitLanguages.Cost
open Fields ReductionLanguages Filter Asymptotics
open scoped BigOperators

theorem weak_envelope (T : ℕ→ℕ) (weak : ReductionCalls.Subexponential T) :
    ∃C : ℕ,∀n,T n≤C*2^n := by
  obtain ⟨n₀,all⟩ := eventually_atTop.mp (weak 1 (by norm_num))
  let C := (Finset.range n₀).sup T+1
  refine ⟨C,fun n => ?_⟩
  by_cases lo : n<n₀
  · have h := Finset.le_sup (f:=T) (Finset.mem_range.mpr lo)
    have pos := Nat.two_pow_pos n
    exact (show T n≤C by unfold C; omega).trans (Nat.le_mul_of_pos_right _ pos)
  · have h := all n (by omega)
    simp only [one_mul,Real.rpow_natCast] at h
    have ub : (T n:ℝ)≤(2:ℝ)^n := by linarith
    have hn : T n≤2^n := by exact_mod_cast ub
    exact hn.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem queries_exp (k n d : ℕ) (guard : n≤d^k) : Sparse.quantity n d≤2^((k+1)*d+2) := by
  have nbound := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=d)).le k
  rw [←pow_mul,Nat.mul_comm d] at nbound
  have p := Nat.mul_le_mul_right (2^d) (guard.trans nbound)
  rw [←pow_add,←Nat.add_one_mul] at p
  unfold Sparse.quantity
  rw [pow_add (2:ℕ) _ 2]
  have z := Nat.two_pow_pos ((k+1)*d)
  omega

theorem root_budget {T : ℕ→ℕ} (k A B : ℕ) (bound : ∀ᶠn in atTop,T n≤2^(A+B*(root k n+1))) :
    (fun n => Real.log ((T n:ℝ)+1)) =O[atTop] (fun n => (n:ℝ)^(((k+1:ℕ):ℝ)⁻¹)) := by
  apply IsBigO.of_bound ((((A:ℝ)+3*B+1)*Real.log 2))
  filter_upwards [bound,eventually_ge_atTop 1] with n time big
  let x := (n:ℝ)^(((k+1:ℕ):ℝ)⁻¹)
  have xp : 1≤x := Real.one_le_rpow (by exact_mod_cast big) (by positivity)
  have gap : (root k n:ℝ)≤x+1 := (root_upper k n).le
  have t : T n+1≤2^(A+B*(root k n+1)+1) := by
    rw [pow_succ]
    have z := Nat.two_pow_pos (A+B*(root k n+1))
    omega
  have logs : Real.log ((T n:ℝ)+1)≤Real.log ((2:ℝ)^(A+B*(root k n+1)+1)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast t)
  rw [Real.log_pow] at logs
  have lg : 0≤Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have ln0 : 0≤Real.log ((T n:ℝ)+1) := Real.log_nonneg (by have h := Nat.cast_nonneg (α:=ℝ) (T n); linarith)
  change ‖Real.log ((T n:ℝ)+1)‖≤_*‖x‖
  rw [Real.norm_eq_abs,abs_of_nonneg ln0,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  refine logs.trans ?_
  rw [mul_assoc]
  have m : ((A+B*(root k n+1)+1:ℕ):ℝ)≤((A:ℝ)+3*B+1)*x := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg B : (0:ℝ)≤B),
      mul_le_mul_of_nonneg_left xp (show (0:ℝ)≤(A:ℝ)+2*B+1 by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right m lg]

theorem all_powers (L : Language)
    (data : ∀k : ℕ,∃D : Decider,∃T : ℕ→ℕ,∃A B : ℕ,DecidesWithin D L T ∧
      ∀ᶠn in atTop,T n≤2^(A+B*(root k n+1))) : Strong L := by
  apply strong_of_logbudgets
  intro ε pos
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have kp : 0<((k+1:ℕ):ℝ) := by positivity
  have low : (((k+1:ℕ):ℝ)⁻¹)<ε/2 := by
    rw [inv_lt_iff_one_lt_mul₀ kp]
    push_cast
    have h := (div_lt_iff₀ pos).mp hk
    nlinarith
  obtain ⟨D,T,A,B,correct,time⟩ := data k
  exact ⟨D,T,correct,(root_budget k A B time).trans (powers_small low).isBigO⟩

end Paper7.CircuitLanguages.Cost
#print axioms Paper7.CircuitLanguages.Cost.weak_envelope
#print axioms Paper7.CircuitLanguages.Cost.all_powers
