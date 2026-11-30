import BinaryTrialQuarter

namespace ETHSharpOuter.Greedy
open scoped BigOperators

theorem pass_trials_at_most_three_quarters {m p : ℕ} (v : Fin m → Bool) (pp : 0<p)
    (large : m ≤ p * Fintype.card {i : Fin m // v i = true}) :
    4 * (∑ a : Trial m p, if rowPass v a then (1:ℕ) else 0) ≤
      3 * Fintype.card (Trial m p) := by
  let P := rowPass (p:=p) v
  have total := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at total
  have q := reject_trials_at_least_quarter (p:=p) v pp large
  rw [←trial_count] at q
  change (Fintype.card (Trial m p)) ≤ 4 * Fintype.card {a // ¬P a} at q
  have s : (∑ a : Trial m p, if P a then (1:ℕ) else 0) = Fintype.card {a // P a} := by
    rw [← Finset.sum_filter, Fintype.card_subtype]
    simp
  change 4 * (∑ a : Trial m p, if P a then (1:ℕ) else 0) ≤ _
  rw [s]
  omega

def residualScore {X : Type*} {m p : ℕ}
    (F : Finset X) (vs : X → Fin m → Bool) (a : Trial m p) : ℕ :=
  ∑ x ∈ F, if rowPass (vs x) a then 1 else 0

theorem binary_greedy_progress {X : Type*} {m p : ℕ}
    (F : Finset X) (vs : X → Fin m → Bool) (pp : 0 < p)
    (large : ∀ x ∈ F, m ≤ p * Fintype.card {i : Fin m // vs x i = true})
    (satCount : ℕ) (head : Trial m p) (rows : List (Trial m p))
    (complete : ∀ a : Trial m p, a ∈ head :: rows) :
    4 * residualScore F vs
      (firstMin (fun a => satCount + residualScore F vs a) head rows) ≤ 3*F.card := by
  let score := residualScore (p:=p) F vs
  let result := firstMin (fun a => satCount + score a) head rows
  have low (a : Trial m p) : score result ≤ score a :=
    minimum_full_counts head rows satCount score a (complete a)
  have mul := Nat.mul_le_mul_left 4 (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => low a))
  have hm := (Finset.sum_le_sum (fun x hx => pass_trials_at_most_three_quarters (vs x) pp (large x hx)) :
    (∑ x ∈ F, 4 * ∑ a : Trial m p, if rowPass (vs x) a then (1:ℕ) else 0) ≤
      ∑ _x ∈ F, 3 * Fintype.card (Trial m p))
  have total : 4*(∑ a : Trial m p, score a) ≤ 3*F.card*Fintype.card (Trial m p) := by
    unfold score residualScore
    rw [Finset.sum_comm, Finset.mul_sum]
    simpa [Finset.sum_const, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm
  have h := mul.trans total
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h
  have z : Fintype.card (Trial m p)*(4*score result) ≤ Fintype.card (Trial m p)*(3*F.card) := by
    convert h using 1 <;> ring
  exact Nat.le_of_mul_le_mul_left z (Fintype.card_pos_iff.mpr ⟨head⟩)

#print axioms pass_trials_at_most_three_quarters
#print axioms binary_greedy_progress
end ETHSharpOuter.Greedy


