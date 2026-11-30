import Paper7.ExternalCoefficientField
import Paper7.AlgebraEuclideanPrice

/-! Extending the coefficient field preserves a simultaneous cut-rank
budget on the original array, including a degeneration of its ordinary sum. -/

noncomputable section

namespace Paper7.BalancedFactors.ScalarExtension

open Finset EuclideanCuts
open scoped BigOperators Classical Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem rank_cap_extended {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J K)
    (R : ℕ) (bound : M.rank ≤ R) : (M.map (algebraMap K L)).rank ≤ R := by
  obtain ⟨A,B,h⟩ := rank_factors M R bound
  have factor : M.map (algebraMap K L) = A.map (algebraMap K L) * B.map (algebraMap K L) := by
    ext i j
    rw [← h]
    simp [Matrix.mul_apply]
  rw [factor]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin R))

variable {E V : Type*} [Fintype E] [DecidableEq E] {J : Type} [Fintype J]

theorem sumClass_extended (p : E → Bool → V) (q : E → ℕ) (cuts : J → V → Bool)
    (rank : J → ℕ) {T : Tensor q K} (source : T ∈ sumClass p q cuts rank) :
    algebraMap K L ∘ T ∈ sumClass p q cuts rank := by
  obtain ⟨Y,bound,total⟩ := source
  refine ⟨fun j => algebraMap K L ∘ Y j,?_,?_⟩
  · intro j
    exact rank_cap_extended (L := L) (cutMatrix q (cutOwner p (cuts j)) (Y j)) _ (bound j)
  · funext x
    rw [total]
    simp [Function.comp_apply,Finset.sum_apply]

theorem cut_border_extended (p : E → Bool → V) (q : E → ℕ) (cuts : J → V → Bool)
    (rank : J → ℕ) {T : Tensor q K} (source : Border (sumClass p q cuts rank) T) :
    Border (sumClass p q cuts rank) (algebraMap K L ∘ T) := by
  intro f vanish
  apply border (L := L) (sumClass p q cuts rank) T source f
  rintro _ ⟨x,hx,rfl⟩
  exact vanish _ (sumClass_extended p q cuts rank hx)

#print axioms rank_cap_extended
#print axioms sumClass_extended
#print axioms cut_border_extended

end Paper7.BalancedFactors.ScalarExtension
