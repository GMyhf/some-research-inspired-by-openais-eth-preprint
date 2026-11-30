import Paper7.RationalChargedNormalizeField
import Paper7.RationalChargedTransfer

/-! Field-domain lower bounds for the original register trace, counting
only its binary arithmetic instructions and allowing free input leaves. -/

namespace Paper7.RationalCharged

open MvPolynomial

variable {I : Type} {F : Type*} [Field F]

theorem original_binary_cost {T : Type*} [Fintype T]
    (D : Set (I → F)) (hD : TraceTransfer.Determining D)
    (allowed : T → Set (I → F)) (tr : T → RationalCircuit.Trace I F)
    (H : MvPolynomial I F) (d L C : ℕ) (hom : H.IsHomogeneous d)
    (lower : RationalSpecialization.ComponentLowerBound H d L)
    (cover : ∀ x ∈ D, ∃ t, x ∈ allowed t)
    (correct : ∀ t x, x ∈ D → x ∈ allowed t → (tr t).run x = some (eval x H))
    (cost : ∀ t, (∃ x ∈ D, x ∈ allowed t) → Normalize.cost (tr t).program ≤ C) :
    L ≤ 36*C+22+5*(d+1).size := by
  apply original_cost D hD allowed (fun t => Normalize.trace (tr t)) H d L C hom lower cover
  · intro t x hx ha
    exact Normalize.successful_field _ _ _ (correct t x hx ha)
  · intro t ht
    rw [Normalize.trace_cost]
    exact cost t ht

theorem original_specialized_binary_cost {J : Type} {T : Type*} [Fintype T]
    (s : I → J ⊕ F) (a : F) (D : Set (J → F)) (hD : TraceTransfer.Determining D)
    (allowed : T → Set (J → F)) (tr : T → RationalCircuit.Trace I F)
    (H : MvPolynomial J F) (d L C : ℕ) (hom : H.IsHomogeneous d)
    (lower : RationalSpecialization.ComponentLowerBound H d L)
    (cover : ∀ x ∈ D, ∃ t, x ∈ allowed t)
    (correct : ∀ t x, x ∈ D → x ∈ allowed t →
      ∃ y, (tr t).run (RationalSpecialization.substitute s x) = some y ∧ a*y = eval x H)
    (cost : ∀ t, (∃ x ∈ D, x ∈ allowed t) → Normalize.cost (tr t).program ≤ C) :
    L ≤ 36*C+46+5*(d+1).size := by
  apply specialized_cost s a D hD allowed (fun t => Normalize.trace (tr t)) H d L C hom lower cover
  · intro t x hx ha
    obtain ⟨y,run_,value_⟩ := correct t x hx ha
    exact ⟨y,Normalize.successful_field _ _ _ run_,value_⟩
  · intro t ht
    rw [Normalize.trace_cost]
    exact cost t ht

end Paper7.RationalCharged

#print axioms Paper7.RationalCharged.original_binary_cost
#print axioms Paper7.RationalCharged.original_specialized_binary_cost
