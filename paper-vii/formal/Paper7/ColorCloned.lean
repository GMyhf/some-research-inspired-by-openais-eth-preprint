import Paper7.ColorSize

/-! The actual occurrence-three colored CNF retains a separate unary
factor slot for each independent original table entry. -/

namespace Paper7.ColorCNF

open ColorFlags CNFCloning DefinitionalCNF
open scoped BigOperators Classical

variable {E V : Type} [Fintype E] [Fintype V]
variable (d : V → ℕ) (port : ∀ v, Fin (d v) → E) {q b : ℕ} (code : Fin q → Word b)

noncomputable def mark (t : Raw d q) : Clone (formula d port code) :=
  root (formula d port code) (.inr ((compile d port code).tableFlag t))

theorem mark_injective : Function.Injective (mark d port code) := by
  intro t u h
  apply flags_injective d port code
  exact Sum.inr.inj ((root_unique _ _ _).mp h)

noncomputable def marked : Finset (Vars d port code) :=
  Finset.univ.image (fun t => Sum.inr ((compile d port code).tableFlag t))

theorem marked_card : (marked d port code).card=entries d q := by
  have hi : Function.Injective (fun t => (Sum.inr ((compile d port code).tableFlag t) : Vars d port code)) :=
    Sum.inr_injective.comp (flags_injective d port code)
  rw [marked,Finset.card_image_of_injective _ hi]
  simp [entries,Raw,Fintype.card_sigma]

theorem marked_incidence (c : Clone (formula d port code)) :
    occurrences (encode (formula d port code)) c+
      markUse (formula d port code) (marked d port code) c≤3 :=
  total_occurrence_three _ _ c

variable {R : Type*} [CommSemiring R]

noncomputable def clonedWeights (X : Raw d q → R) : Clone (formula d port code) → Bool → R :=
  WeightedInjection.weights (mark d port code) X

theorem cloned_weight (X : Raw d q → R) (y : Clone (formula d port code) → Bool) :
    (∏ c, clonedWeights d port code X c (y c))=
      ∏ v, literalWeights d port code X v (y (root (formula d port code) v)) := by
  have hi : Function.Injective (fun t => (Sum.inr ((compile d port code).tableFlag t) : Vars d port code)) :=
    Sum.inr_injective.comp (flags_injective d port code)
  rw [clonedWeights,WeightedInjection.product _ (mark_injective d port code),
    literalWeights,WeightedInjection.product _ hi]
  rfl

theorem cloned_polynomial (hc : Function.Injective code) (X : Raw d q → R) :
    (∑ y : {y : Clone (formula d port code) → Bool //
        Holds (encode (formula d port code)) y},
      ∏ c, clonedWeights d port code X c (y.val c))=
      ∑ α : E → Fin q, ∏ v, X ⟨v,fun i => α (port v i)⟩ := by
  simp_rw [cloned_weight]
  have hh := weighted_parsimonious (formula d port code)
    (fun x => ∏ v, literalWeights d port code X v (x v))
  calc
    _=∑ x : {x : Vars d port code → Bool // Holds (formula d port code) x},
      ∏ v, literalWeights d port code X v (x.val v) := by convert hh using 1
    _=_ := weighted_polynomial d port code hc X

#print axioms mark_injective
#print axioms marked_card
#print axioms marked_incidence
#print axioms cloned_polynomial

end Paper7.ColorCNF
