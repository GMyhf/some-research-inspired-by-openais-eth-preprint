import Paper7.QueryBarrier
import DyadicEnvelope
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! The operational block-query theorem. A legal query can inspect at most
2^d original table entries and is charged c(d). The lower bound is proved for
the adaptive protocol semantics, and the upper bound constructs actual OR
queries. Only oracle charges are counted here; address preparation is not a
free bit-time claim. -/

namespace Paper7.BlockOptimality

open scoped BigOperators
open Paper7.QueryBarrier NativeComplexity.DyadicEnvelope

variable {α β : Type*} [DecidableEq α]

def Admissible (c : ℕ → ℝ) (w : ℕ) : Protocol α β → Prop
  | .halt _ => True
  | .ask q next =>
      (∃ d ≤ w, q.support.card ≤ 2 ^ d ∧ q.charge = c d) ∧
      ∀ b, Admissible c w (next b)

noncomputable def density (c : ℕ → ℝ) (w : ℕ) : ℝ :=
  prefixMin (fun d => c d / (2 : ℝ) ^ d) w

theorem density_nonneg (c : ℕ → ℝ) (w : ℕ)
    (hc : ∀ d ≤ w, 0 ≤ c d) : 0 ≤ density c w := by
  apply le_prefixMin
  intro d hd
  exact div_nonneg (hc d hd) (pow_nonneg (by norm_num) _)

theorem admissible_priced (c : ℕ → ℝ) (w : ℕ)
    (hc : ∀ d ≤ w, 0 ≤ c d) (t : Protocol α β)
    (ht : Admissible c w t) : t.Priced (density c w) := by
  induction t with
  | halt b => trivial
  | ask q next ih =>
    obtain ⟨⟨d, hd, hcard, hcost⟩, hn⟩ := ht
    refine ⟨?_, fun b => ih b (hn b)⟩
    rw [hcost]
    have h₁ : density c w * (2 : ℝ) ^ d ≤ c d :=
      (le_div_iff₀ (pow_pos (by norm_num) _)).mp (prefixMin_le _ hd)
    have h₂ : (q.support.card : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hcard
    exact (mul_le_mul_of_nonneg_left h₂ (density_nonneg c w hc)).trans h₁

theorem adaptive_lower_bound [Fintype α] (c : ℕ → ℝ) (w : ℕ)
    (hc : ∀ d ≤ w, 0 ≤ c d) (hcard : Fintype.card α = 2 ^ w)
    (t : Protocol α β) (ht : Admissible c w t)
    (hz : t.eval zeroTable = false)
    (hs : ∀ a, t.eval (singletonTable a) = true) :
    envelope c w ≤ t.cost zeroTable := by
  have h := deterministic_cost_lower_bound t (density c w)
    (density_nonneg c w hc) (admissible_priced c w hc t ht) hz hs
  simpa [hcard, envelope, density, mul_comm] using h

theorem randomized_lower_bound [Fintype α] {Ω : Type*} [Fintype Ω]
    (c : ℕ → ℝ) (w : ℕ) (hc : ∀ d ≤ w, 0 ≤ c d)
    (hcard : Fintype.card α = 2 ^ w) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (t : Ω → Protocol α β) (ht : ∀ ω, Admissible c w (t ω)) (ε : ℝ)
    (hz : acceptProb μ t zeroTable ≤ ε)
    (hs : ∀ a, 1 - ε ≤ acceptProb μ t (singletonTable a)) :
    (1 - 2 * ε) * envelope c w ≤ ∑ ω, μ ω * (t ω).cost zeroTable := by
  have h := randomized_expected_cost_lower_bound μ hμ t (density c w) ε
    (density_nonneg c w hc) (fun ω => admissible_priced c w hc (t ω) (ht ω)) hz hs
  convert h using 1
  simp only [envelope, density, hcard, Nat.cast_pow, Nat.cast_ofNat]
  ring

noncomputable def orQuery (s : Finset α) (c : ℝ) : LocalQuery α Bool := by
  classical
  exact {
    support := s
    answer := fun x => decide (∃ a ∈ s, x a = true)
    locality := by
      intro x y h
      congr 1
      apply propext
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨a, ha, (h a ha) ▸ hx⟩
      · rintro ⟨a, ha, hy⟩
        exact ⟨a, ha, (h a ha).symm ▸ hy⟩
    charge := c
  }

def scan : List (LocalQuery α Bool) → Bool → Protocol α Bool
  | [], b => .halt b
  | q :: qs, b => .ask q (fun a => scan qs (b || a))

theorem scan_eval_true (qs : List (LocalQuery α Bool)) (b : Bool) (x : α → Bool) :
    (scan qs b).eval x = true ↔ b = true ∨ ∃ q ∈ qs, q.answer x = true := by
  induction qs generalizing b with
  | nil => simp [scan, Protocol.eval]
  | cons q qs ih =>
    simp only [scan, Protocol.eval, ih, Bool.or_eq_true, List.mem_cons]
    aesop

theorem scan_cost (qs : List (LocalQuery α Bool)) (b : Bool) (x : α → Bool)
    (c : ℝ) (hc : ∀ q ∈ qs, q.charge = c) :
    (scan qs b).cost x = qs.length * c := by
  induction qs generalizing b with
  | nil => simp [scan, Protocol.cost]
  | cons q qs ih =>
    simp only [scan, Protocol.cost]
    rw [hc q (by simp), ih _ (fun z hz => hc z (by simp [hz]))]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem scan_admissible (qs : List (LocalQuery α Bool)) (b : Bool)
    (c : ℕ → ℝ) (w : ℕ)
    (h : ∀ q ∈ qs, ∃ d ≤ w, q.support.card ≤ 2 ^ d ∧ q.charge = c d) :
    Admissible c w (scan qs b) := by
  induction qs generalizing b with
  | nil => trivial
  | cons q qs ih =>
    exact ⟨h q (by simp), fun a => ih _ (fun z hz => h z (by simp [hz]))⟩

noncomputable def fiber [Fintype α] {n m : ℕ}
    (e : α ≃ Fin n × Fin m) (j : Fin n) : Finset α := by
  classical
  exact Finset.univ.image (fun b : Fin m => e.symm (j,b))

theorem fiber_card [Fintype α] {n m : ℕ}
    (e : α ≃ Fin n × Fin m) (j : Fin n) : (fiber e j).card = m := by
  classical
  unfold fiber
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have he := e.symm.injective h
    exact congrArg Prod.snd he

theorem mem_fiber [Fintype α] {n m : ℕ}
    (e : α ≃ Fin n × Fin m) (a : α) : a ∈ fiber e (e a).1 := by
  classical
  unfold fiber
  exact Finset.mem_image.mpr ⟨(e a).2, Finset.mem_univ _, by simp⟩

theorem block_scan_correct [Fintype α] {n m : ℕ}
    (e : α ≃ Fin n × Fin m) (c : ℝ) (x : α → Bool) :
    (scan (List.ofFn (fun j => orQuery (fiber e j) c)) false).eval x = true ↔
      ∃ a, x a = true := by
  classical
  rw [scan_eval_true]
  simp only [Bool.false_eq_true, false_or, List.mem_ofFn]
  constructor
  · rintro ⟨q, ⟨j, rfl⟩, h⟩
    simp only [orQuery, decide_eq_true_eq] at h
    obtain ⟨a, _, ha⟩ := h
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨orQuery (fiber e (e a).1) c, ⟨(e a).1, rfl⟩, ?_⟩
    simp only [orQuery, decide_eq_true_eq]
    exact ⟨a, mem_fiber e a, ha⟩

theorem block_upper_bound [Fintype α] (c : ℕ → ℝ) (w d : ℕ)
    (hd : d ≤ w) (hcard : Fintype.card α = 2 ^ w) :
    ∃ t : Protocol α Bool, Admissible c w t ∧
      (∀ x, t.eval x = true ↔ ∃ a, x a = true) ∧
      (∀ x, t.cost x = (2 : ℝ) ^ (w-d) * c d) := by
  classical
  have hprod : Fintype.card α =
      Fintype.card (Fin (2^(w-d)) × Fin (2^d)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, hcard, ← pow_add, Nat.sub_add_cancel hd]
  let e := Fintype.equivOfCardEq hprod
  let qs := List.ofFn (fun j => orQuery (fiber e j) (c d))
  refine ⟨scan qs false, ?_, ?_, ?_⟩
  · apply scan_admissible
    intro q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨d, hd, by simp [orQuery, fiber_card], rfl⟩
  · exact block_scan_correct e (c d)
  · intro x
    have hc : ∀ q ∈ qs, q.charge = c d := by
      intro q hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      rfl
    simpa [qs] using scan_cost qs false x (c d) hc

theorem exact_optimum [Fintype α] (c : ℕ → ℝ) (w : ℕ)
    (hc : ∀ d ≤ w, 0 ≤ c d) (hcard : Fintype.card α = 2 ^ w) :
    (∃ t : Protocol α Bool, Admissible c w t ∧
      (∀ x, t.eval x = true ↔ ∃ a, x a = true) ∧
      (∀ x, t.cost x = envelope c w)) ∧
    (∀ t : Protocol α Bool, Admissible c w t →
      (∀ x, t.eval x = true ↔ ∃ a, x a = true) → envelope c w ≤ t.cost zeroTable) := by
  constructor
  · obtain ⟨d, hd, he⟩ := envelope_attained c w
    obtain ⟨t, ht, heval, hcost⟩ := block_upper_bound (α := α) c w d hd hcard
    exact ⟨t, ht, heval, fun x => (hcost x).trans he.symm⟩
  · intro t ht heval
    apply adaptive_lower_bound c w hc hcard t ht
    · have h := heval zeroTable
      simp only [zeroTable, Bool.false_eq_true, exists_false, iff_false] at h
      exact Bool.eq_false_iff.mpr h
    · intro a
      apply (heval (singletonTable a)).mpr
      exact ⟨a, by simp [singletonTable]⟩

#print axioms density_nonneg
#print axioms admissible_priced
#print axioms adaptive_lower_bound
#print axioms randomized_lower_bound
#print axioms scan_eval_true
#print axioms scan_cost
#print axioms scan_admissible
#print axioms fiber_card
#print axioms mem_fiber
#print axioms block_scan_correct
#print axioms block_upper_bound
#print axioms exact_optimum

end Paper7.BlockOptimality
