import Paper7.AlgebraFiniteHilbertChart

/-! Exact compatibility of the common charts when more sites are present. -/

noncomputable section

namespace Paper7.FiniteHilbertChart

open scoped Classical

variable {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem span_le (y : I → H) (z : J → H) (f : I → J) (h : ∀ i, y i = z (f i)) :
    span y ≤ span z := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,rfl⟩
  rw [h i]
  exact Submodule.subset_span (Set.mem_range_self (f i))

def inclusion (y : I → H) (z : J → H) (f : I → J) (h : ∀ i, y i = z (f i)) :
    span y →ₗᵢ[ℝ] span z where
  toLinearMap := Submodule.inclusion (span_le y z f h)
  norm_map' _ := rfl

theorem inclusion_lifted (y : I → H) (z : J → H) (f : I → J)
    (h : ∀ i, y i = z (f i)) (i : I) :
    inclusion y z f h (lifted y i) = lifted z (f i) := by
  exact Subtype.ext (h i)

theorem subspaceSites_image (y : I → H) (z : J → H) (f : I → J)
    (h : ∀ i, y i = z (f i)) (U : Finset I) :
    (subspaceSites y U).image (inclusion y z f h) = subspaceSites z (U.image f) := by
  simp only [subspaceSites, Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact inclusion_lifted y z f h i

variable [Fintype I] [Fintype J]

def chartEmbedding (y : I → H) (z : J → H) (f : I → J) (h : ∀ i, y i = z (f i)) :
    EuclideanSpace ℝ (Fin (dimension y)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (dimension z)) :=
  (chart z).toLinearIsometry.comp
    ((inclusion y z f h).comp (chart y).symm.toLinearIsometry)

theorem chartEmbedding_point (y : I → H) (z : J → H) (f : I → J)
    (h : ∀ i, y i = z (f i)) (i : I) :
    chartEmbedding y z f h (point y i) = point z (f i) := by
  simp [chartEmbedding, point, inclusion_lifted]

#print axioms inclusion
#print axioms subspaceSites_image
#print axioms chartEmbedding_point

end Paper7.FiniteHilbertChart
