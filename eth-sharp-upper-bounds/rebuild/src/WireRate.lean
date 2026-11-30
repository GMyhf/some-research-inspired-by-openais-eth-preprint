import CompactWires
import ChooseEntropy

/-!
# Exact polylogarithmic-incidence specialization of the wire bound
-/
namespace SharpETH.Compact
open scoped BigOperators

/-- Explicit integer wire budget from the density ratio cap.
The rounded coefficient `+2` absorbs the factor e in the binomial estimate. -/
theorem wire_budget_pow_ratio {α : Type} (s : Finset α) (n d : α → ℕ) (K η : ℕ)
    (hlegal : ∀ a ∈ s, d a ≤ n a) (hd : (∑ a ∈ s, d a) ≤ K)
    (hN : (∑ a ∈ s, n a) + K ≤ 2^η*K) :
    (∑ a ∈ s, Nat.clog 2 ((n a).choose (d a))) ≤ s.card + K*(η+2) := by
  let N := ∑ a ∈ s, n a
  have HN : ((N+K : ℕ):ℝ) ≤ (2:ℝ)^η*K := by exact_mod_cast hN
  have he := ETHSharp.ChooseEntropy.logb_choose_le (N+K) K ((2:ℝ)^η)
    (by positivity) (by omega) HN
  have half : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    linarith
  have hp : (0:ℝ) < Real.log 2 := by positivity
  have hreal : ((Nat.log 2 ((N+K).choose K)) : ℝ) ≤ (K:ℝ)*(η+2) := by
    calc
      _ ≤ Real.logb 2 ((N+K).choose K : ℝ) :=
        Real.natLog_le_logb ((N+K).choose K) 2
      _ ≤ _ := by
        apply he.trans
        rw [Real.log_pow, div_le_iff₀ hp]
        have hh : (1:ℝ)+η*Real.log 2 ≤ (η+2)*Real.log 2 := by nlinarith
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ K by exact Nat.cast_nonneg _))
  have hnat : Nat.log 2 ((N+K).choose K) ≤ K*(η+2) := by exact_mod_cast hreal
  exact (wire_budget s n d K hlegal hd).trans (Nat.add_le_add_left hnat _)

/-- For N≤K lam^c, the total Boolean wire cost is at most the number of
groups-pairs plus K·(c ceil(log₂ lam)+3), including empty and unique blocks. -/
theorem wire_budget_polylog {α : Type} (s : Finset α) (n d : α → ℕ)
    (K lam c : ℕ) (hlegal : ∀ a ∈ s, d a ≤ n a) (hd : (∑ a ∈ s, d a) ≤ K)
    (hN : (∑ a ∈ s, n a) ≤ K*lam^c) :
    (∑ a ∈ s, Nat.clog 2 ((n a).choose (d a))) ≤ s.card + K*(c*Nat.clog 2 lam+3) := by
  let ν := Nat.clog 2 lam
  have hlam : lam ≤ 2^ν := Nat.le_pow_clog (by decide) lam
  have hpow : lam^c ≤ 2^(ν*c) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hlam c
  have hr : (∑ a ∈ s, n a) + K ≤ 2^(c*ν+1)*K := by
    calc
      _ ≤ K*lam^c+K := Nat.add_le_add_right hN K
      _ ≤ K * 2^(ν*c)+K := Nat.add_le_add_right (Nat.mul_le_mul_left K hpow) K
      _ = K * (2^(ν*c)+1) := by ring
      _ ≤ _ := by
        rw [pow_succ, Nat.mul_comm c ν, Nat.mul_comm _ K]
        apply Nat.mul_le_mul_left
        have h : 1 ≤ (2:ℕ)^(ν*c) := Nat.pow_pos (by decide)
        omega
  simpa [ν, Nat.add_assoc] using wire_budget_pow_ratio s n d K (c*ν+1) hlegal hd hr

#print axioms wire_budget_pow_ratio
#print axioms wire_budget_polylog
end SharpETH.Compact

