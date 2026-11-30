import Paper7.ExternalTwoSiteMatrix
import Paper7.AlgebraSignalPrice

/-! Two physical sites turn the original Cartesian signal tables into
ordinary matrices, including empty alphabets and shared register inputs. -/

noncomputable section

namespace Paper7.ExternalPrice.TwoSite

open SignalPrice MaskRank
open scoped BigOperators Classical

def labels (A : Format Bool) : Labels A ≃ (A false).ix × (A true).ix where
  toFun z := (z false,z true)
  invFun p := fun b => Bool.rec p.1 p.2 b
  left_inv z := funext fun b => by cases b <;> rfl
  right_inv p := rfl

def matrix (A : Format Bool) (T : Array A) : Matrix (A false).ix (A true).ix F₂ :=
  fun l r => T ((labels A).symm (l,r))

theorem matrix_injective (A : Format Bool) : Function.Injective (matrix A) := by
  intro T U eq
  funext z
  have h := congrFun (congrFun eq (z false)) (z true)
  change T ((labels A).symm (labels A z)) = U ((labels A).symm (labels A z)) at h
  simpa using h

/-- Formula (8) on the literal two-site tables, with rank as the elementary
normalized value, follows entirely from the two matrix factorizations. -/
theorem rank_eight (A : Format Bool) {J : Type*} (s : Finset J) (T : J → Array A) (X Y : Array A) :
    (matrix A (∑ j ∈ s,T j)).rank ≤ ∑ j ∈ s,(matrix A (T j)).rank ∧
    (matrix A (X * Y)).rank ≤ (matrix A X).rank * (matrix A Y).rank := by
  have sum : matrix A (∑ j ∈ s,T j) = ∑ j ∈ s,matrix A (T j) := by
    ext l r
    simp only [matrix,Matrix.sum_apply,Finset.sum_apply]
  rw [sum]
  exact ⟨finite_sum_rank _ _,matching_rank _ _⟩

#print axioms matrix_injective
#print axioms rank_eight

end Paper7.ExternalPrice.TwoSite
