import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Adaptive oracle semantics and an actual zero-input execution lower bound.
The input table is accessible only through `LocalQuery.answer`; the locality
proof is part of a query's interface, not an assumption about its runtime.
All statements below allow arbitrary local answer functions and full adaptivity.
-/

namespace Paper7.QueryBarrier

open scoped BigOperators

variable {α β : Type*} [DecidableEq α]

structure LocalQuery (α β : Type*) [DecidableEq α] where
  support : Finset α
  answer : (α → Bool) → β
  locality : ∀ x y, (∀ a ∈ support, x a = y a) → answer x = answer y
  charge : ℝ

inductive Protocol (α β : Type*) [DecidableEq α] where
  | halt (value : Bool)
  | ask (q : LocalQuery α β) (next : β → Protocol α β)

namespace Protocol

def eval : Protocol α β → (α → Bool) → Bool
  | .halt b, _ => b
  | .ask q next, x => (next (q.answer x)).eval x

def footprint : Protocol α β → (α → Bool) → Finset α
  | .halt _, _ => ∅
  | .ask q next, x => q.support ∪ (next (q.answer x)).footprint x

def cost : Protocol α β → (α → Bool) → ℝ
  | .halt _, _ => 0
  | .ask q next, x => q.charge + (next (q.answer x)).cost x

def Priced (ρ : ℝ) : Protocol α β → Prop
  | .halt _ => True
  | .ask q next => ρ * q.support.card ≤ q.charge ∧ ∀ b, (next b).Priced ρ

theorem eval_eq_of_agree (t : Protocol α β) (x y : α → Bool)
    (h : ∀ a ∈ t.footprint x, x a = y a) : t.eval x = t.eval y := by
  induction t with
  | halt b => rfl
  | ask q next ih =>
    have hq : q.answer x = q.answer y := q.locality x y (by
      intro a ha
      exact h a (Finset.mem_union_left _ ha))
    change (next (q.answer x)).eval x = (next (q.answer y)).eval y
    rw [← hq]
    apply ih
    intro a ha
    exact h a (Finset.mem_union_right _ ha)

theorem footprint_price (t : Protocol α β) (x : α → Bool)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hp : t.Priced ρ) :
    ρ * (t.footprint x).card ≤ t.cost x := by
  induction t with
  | halt b => simp [footprint, cost]
  | ask q next ih =>
    obtain ⟨hq, hn⟩ := hp
    have hi := ih (q.answer x) (hn (q.answer x))
    have hc : ((q.support ∪ (next (q.answer x)).footprint x).card : ℝ) ≤
        q.support.card + ((next (q.answer x)).footprint x).card := by
      exact_mod_cast Finset.card_union_le q.support ((next (q.answer x)).footprint x)
    have hm := mul_le_mul_of_nonneg_left hc hρ
    dsimp [footprint, cost]
    nlinarith

end Protocol

def zeroTable : α → Bool := fun _ => false

def singletonTable (a : α) : α → Bool := fun b => decide (b = a)

theorem singleton_indistinguishable (t : Protocol α β) (a : α)
    (ha : a ∉ t.footprint zeroTable) :
    t.eval zeroTable = t.eval (singletonTable a) := by
  apply t.eval_eq_of_agree
  intro b hb
  have hba : b ≠ a := by intro e; subst b; exact ha hb
  simp [zeroTable, singletonTable, hba]

theorem singleton_must_be_queried (t : Protocol α β) (a : α)
    (hz : t.eval zeroTable = false) (hs : t.eval (singletonTable a) = true) :
    a ∈ t.footprint zeroTable := by
  by_contra ha
  have he := singleton_indistinguishable t a ha
  rw [hz, hs] at he
  contradiction

theorem exact_zero_footprint [Fintype α] (t : Protocol α β)
    (hz : t.eval zeroTable = false)
    (hs : ∀ a, t.eval (singletonTable a) = true) :
    t.footprint zeroTable = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro a
  exact singleton_must_be_queried t a hz (hs a)

theorem deterministic_cost_lower_bound [Fintype α] (t : Protocol α β)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hp : t.Priced ρ)
    (hz : t.eval zeroTable = false)
    (hs : ∀ a, t.eval (singletonTable a) = true) :
    ρ * Fintype.card α ≤ t.cost zeroTable := by
  have h := t.footprint_price zeroTable ρ hρ hp
  rwa [exact_zero_footprint t hz hs, Finset.card_univ] at h

def indicator (b : Bool) : ℝ := if b then 1 else 0

theorem acceptance_difference_le_hit (t : Protocol α β) (a : α) :
    indicator (t.eval (singletonTable a)) - indicator (t.eval zeroTable) ≤
      if a ∈ t.footprint zeroTable then 1 else 0 := by
  by_cases ha : a ∈ t.footprint zeroTable
  · rw [if_pos ha]
    cases hs : t.eval (singletonTable a) <;> cases hz : t.eval zeroTable <;>
      norm_num [indicator]
  · rw [if_neg ha, ← singleton_indistinguishable t a ha]
    simp

section Random

variable {Ω : Type*} [Fintype Ω]

def acceptProb (μ : Ω → ℝ) (t : Ω → Protocol α β) (x : α → Bool) : ℝ :=
  ∑ ω, μ ω * indicator ((t ω).eval x)

def hitProb (μ : Ω → ℝ) (t : Ω → Protocol α β) (a : α) : ℝ :=
  ∑ ω, μ ω * (if a ∈ (t ω).footprint zeroTable then 1 else 0)

theorem acceptance_difference_le_hitProb (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (t : Ω → Protocol α β) (a : α) :
    acceptProb μ t (singletonTable a) - acceptProb μ t zeroTable ≤ hitProb μ t a := by
  simp only [acceptProb, hitProb, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_le_sum (fun ω _ =>
    mul_le_mul_of_nonneg_left (acceptance_difference_le_hit (t ω) a) (hμ ω))

theorem correct_singleton_hit_probability (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (t : Ω → Protocol α β) (ε : ℝ) (a : α)
    (hz : acceptProb μ t zeroTable ≤ ε)
    (hs : 1 - ε ≤ acceptProb μ t (singletonTable a)) :
    1 - 2 * ε ≤ hitProb μ t a := by
  have h := acceptance_difference_le_hitProb μ hμ t a
  linarith

theorem total_hit_probability [Fintype α] (μ : Ω → ℝ) (t : Ω → Protocol α β) :
    (∑ a, hitProb μ t a) =
      ∑ ω, μ ω * ((t ω).footprint zeroTable).card := by
  classical
  unfold hitProb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.mul_sum]
  congr 1
  simp

theorem randomized_expected_cost_lower_bound [Fintype α]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (t : Ω → Protocol α β)
    (ρ ε : ℝ) (hρ : 0 ≤ ρ) (hp : ∀ ω, (t ω).Priced ρ)
    (hz : acceptProb μ t zeroTable ≤ ε)
    (hs : ∀ a, 1 - ε ≤ acceptProb μ t (singletonTable a)) :
    ρ * ((1 - 2 * ε) * Fintype.card α) ≤
      ∑ ω, μ ω * (t ω).cost zeroTable := by
  have hhit : (1 - 2 * ε) * Fintype.card α ≤
      ∑ ω, μ ω * ((t ω).footprint zeroTable).card := by
    rw [← total_hit_probability]
    calc
      (1 - 2 * ε) * Fintype.card α = ∑ _a : α, (1 - 2 * ε) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ ∑ a, hitProb μ t a := Finset.sum_le_sum (fun a _ =>
        correct_singleton_hit_probability μ hμ t ε a hz (hs a))
  calc
    ρ * ((1 - 2 * ε) * Fintype.card α) ≤
        ρ * ∑ ω, μ ω * ((t ω).footprint zeroTable).card :=
      mul_le_mul_of_nonneg_left hhit hρ
    _ = ∑ ω, μ ω * (ρ * ((t ω).footprint zeroTable).card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ ≤ ∑ ω, μ ω * (t ω).cost zeroTable := by
      exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
        ((t ω).footprint_price zeroTable ρ hρ (hp ω)) (hμ ω))

end Random

#print axioms Protocol.eval_eq_of_agree
#print axioms Protocol.footprint_price
#print axioms singleton_indistinguishable
#print axioms singleton_must_be_queried
#print axioms exact_zero_footprint
#print axioms deterministic_cost_lower_bound
#print axioms acceptance_difference_le_hit
#print axioms acceptance_difference_le_hitProb
#print axioms correct_singleton_hit_probability
#print axioms total_hit_probability
#print axioms randomized_expected_cost_lower_bound

end Paper7.QueryBarrier
