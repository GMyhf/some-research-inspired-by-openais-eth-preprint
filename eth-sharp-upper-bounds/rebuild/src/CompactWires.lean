import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Compact support budgets for Appendix D

Pure finite certificate lemmas. These bound the wire count without
materializing the Cartesian product of support lists.
-/
namespace SharpETH.Compact
open scoped BigOperators

theorem choose_mul_choose_le (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  induction a generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp
  | succ a ih =>
    cases i with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      exact Nat.choose_le_choose _ (Nat.le_add_left b (a + 1))
    | succ i =>
      rw [Nat.choose_succ_succ, Nat.add_mul]
      have e₁ : a.succ + b = (a+b).succ := by omega
      have e₂ : i.succ + j = (i+j).succ := by omega
      rw [e₁, e₂, Nat.choose_succ_succ]
      have e₃ : i.succ + j = (i+j).succ := by omega
      exact Nat.add_le_add (ih i) (e₃ ▸ ih i.succ)

theorem prod_choose_le_choose {α : Type} (s : Finset α) (n d : α → ℕ) :
    (∏ a ∈ s, (n a).choose (d a)) ≤
      (∑ a ∈ s, n a).choose (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans (choose_mul_choose_le _ _ _ _)

theorem choose_le_choose_slack (N d K : ℕ) (h : d ≤ K) :
    N.choose d ≤ (N+K).choose K := by
  have hp : 1 ≤ K.choose (K-d) := Nat.choose_pos (Nat.sub_le K d)
  have hmain := choose_mul_choose_le N K d (K-d)
  rw [Nat.add_sub_of_le h] at hmain
  have hp' := Nat.mul_le_mul_left (N.choose d) hp
  rw [Nat.mul_one] at hp'
  exact hp'.trans hmain

theorem clog_le_log_succ (x : ℕ) : Nat.clog 2 x ≤ Nat.log 2 x + 1 :=
  (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_pow_succ_log_self (by decide) x).le

theorem sum_log_le_log_product {α : Type} (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, f a ≠ 0) :
    (∑ a ∈ s, Nat.log 2 (f a)) ≤ Nat.log 2 (∏ a ∈ s, f a) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun a ha => Nat.pow_log_le_self 2 (hf a ha))

/-- Here one index is one test-group/variable-group pair and the budget
counts actual fixed-length binary wires per pair. -/
theorem wire_budget {α : Type} (s : Finset α) (n d : α → ℕ) (K : ℕ)
    (hlegal : ∀ a ∈ s, d a ≤ n a) (hd : (∑ a ∈ s, d a) ≤ K) :
    (∑ a ∈ s, Nat.clog 2 ((n a).choose (d a))) ≤
      s.card + Nat.log 2 (((∑ a ∈ s, n a) + K).choose K) := by
  let f (a : α) := (n a).choose (d a)
  have hf : ∀ a ∈ s, f a ≠ 0 := fun a ha => (Nat.choose_pos (hlegal a ha)).ne'
  have hp : (∏ a ∈ s, f a) ≤ ((∑ a ∈ s, n a) + K).choose K :=
    (prod_choose_le_choose s n d).trans (choose_le_choose_slack _ _ _ hd)
  calc
    _ ≤ ∑ a ∈ s, (Nat.log 2 (f a)+1) :=
      Finset.sum_le_sum (fun a _ => clog_le_log_succ (f a))
    _ = s.card + (∑ a ∈ s, Nat.log 2 (f a)) := by
      rw [Finset.sum_add_distrib]
      simp [Nat.add_comm]
    _ ≤ _ := Nat.add_le_add_left ((sum_log_le_log_product s f hf).trans
            (Nat.log_mono_right hp)) _

theorem zero_wire_of_unique {n d : ℕ} (h : n.choose d = 1) :
    Nat.clog 2 (n.choose d) = 0 := by simp [h]

/-- No pair has more wires than physical incidences. Thus one gets the
maximum-degree bound by counting incidences of the group, not occurrences
of individual tests or variables. -/
theorem wires_le_incidence (n d : ℕ) : Nat.clog 2 (n.choose d) ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.choose_le_two_pow n d)

#print axioms wires_le_incidence
#print axioms choose_mul_choose_le
#print axioms prod_choose_le_choose
#print axioms choose_le_choose_slack
#print axioms clog_le_log_succ
#print axioms sum_log_le_log_product
#print axioms wire_budget
#print axioms zero_wire_of_unique
end SharpETH.Compact
