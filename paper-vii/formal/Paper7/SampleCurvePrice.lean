import Mathlib.Data.Nat.Choose.Factorization

/-! Dyadic layers in the extremal price of a binomial on finitely many sampled words. -/

namespace Paper7.SampleCurve

open Finset
open scoped BigOperators

/-- The cutoff may be shared by all smaller degrees in a recursive interpolant. -/
def price (B m k : ℕ) : ℕ :=
  ∑ v ∈ Ico 1 (B + 1), min k (m / 2 ^ v)

@[simp] theorem price_zero (B m : ℕ) : price B m 0 = 0 := by simp [price]

theorem price_mono (B m : ℕ) {k l : ℕ} (h : k ≤ l) : price B m k ≤ price B m l := by
  exact sum_le_sum fun _ _ => min_le_min_right _ h

theorem layers {B i : ℕ} (hi : 0 < i) (hB : i ≤ B) :
    i.factorization 2 = ∑ v ∈ Ico 1 (B + 1), if 2 ^ v ∣ i then 1 else 0 := by
  rw [Finset.sum_boole]
  exact Nat.factorization_eq_card_pow_dvd_of_lt Nat.prime_two hi
    ((hB.trans (Nat.le_succ _)).trans_lt (B + 1).lt_two_pow_self)

private theorem increment {m i k q : ℕ} (hi : 0 < i) (him : i ≤ m) (hq : 0 < q) :
    (if q ∣ i then 1 else 0) + min k ((i - 1) / q) ≤ min (k + 1) (m / q) := by
  have hdiv : i / q ≤ m / q := Nat.div_le_div_right him
  by_cases hd : q ∣ i
  · have hlt : (i - 1) / q < i / q := by
      apply (Nat.div_lt_iff_lt_mul hq).2
      rw [Nat.div_mul_cancel hd]
      omega
    rw [if_pos hd]
    exact le_min (by omega) (by omega)
  · rw [if_neg hd, zero_add]
    exact le_min (by omega) ((min_le_right _ _).trans (Nat.div_le_div_right (by omega : i - 1 ≤ m)))

/-- Dividing by i costs its full dyadic valuation. Subsequent indices are strictly smaller. -/
theorem step {B m i k : ℕ} (hi : 0 < i) (him : i ≤ m) (hm : m ≤ B) :
    i.factorization 2 + price B (i - 1) k ≤ price B m (k + 1) := by
  rw [layers hi (him.trans hm)]
  unfold price
  rw [← sum_add_distrib]
  exact sum_le_sum fun v _ => increment hi him (Nat.two_pow_pos v)

theorem full {B m k : ℕ} (hm : m ≤ B) (hk : m / 2 ≤ k) :
    price B m k = m.factorial.factorization 2 := by
  rw [Nat.factorization_factorial Nat.prime_two (n := m) (b := B+1)
    ((Nat.log_le_self 2 m).trans_lt (by omega))]
  apply sum_congr rfl
  intro v hv
  have hv' : 1 ≤ v := (mem_Ico.mp hv).1
  have hpow : 2 ≤ 2 ^ v := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv'
  exact min_eq_right ((Nat.div_le_div_left hpow (by decide : 0 < 2)).trans hk)

theorem below_full {B m k : ℕ} (hm : m ≤ B) (hk : k < m / 2) :
    price B m k < m.factorial.factorization 2 := by
  rw [← full (B := B) hm (le_refl (m / 2))]
  apply sum_lt_sum
  · intro v _
    exact min_le_min_right _ hk.le
  · refine ⟨1, mem_Ico.mpr ⟨le_refl _, by omega⟩, ?_⟩
    simp [min_eq_left hk.le, hk]

end Paper7.SampleCurve
