import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! One finite Euclidean chart for every site of a finite Hilbert placement.
All sub-supports use this same chart. The ambient Hilbert space need not be
finite dimensional, and coincident original sites remain coincident. -/

noncomputable section

namespace Paper7.FiniteHilbertChart

open scoped RealInnerProductSpace Classical

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def span (y : I → H) : Submodule ℝ H := Submodule.span ℝ (Set.range y)

instance span_finiteDimensional (y : I → H) : FiniteDimensional ℝ (span y) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range y)

def lifted (y : I → H) (i : I) : span y :=
  ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩

def dimension (y : I → H) : ℕ := Module.finrank ℝ (span y)

def chart (y : I → H) : span y ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (dimension y)) :=
  (stdOrthonormalBasis ℝ (span y)).repr

def point (y : I → H) (i : I) : EuclideanSpace ℝ (Fin (dimension y)) :=
  chart y (lifted y i)

def realize (y : I → H) : EuclideanSpace ℝ (Fin (dimension y)) →ₗᵢ[ℝ] H :=
  (span y).subtypeₗᵢ.comp (chart y).symm.toLinearIsometry

theorem realize_point (y : I → H) (i : I) : realize y (point y i) = y i := by
  simp [realize, point, lifted]

theorem point_dist (y : I → H) (i j : I) : dist (point y i) (point y j) = dist (y i) (y j) := by
  exact ((realize y).dist_map (point y i) (point y j)).symm.trans
    (by rw [realize_point, realize_point])

theorem point_inner (y : I → H) (i j : I) :
    inner ℝ (point y i) (point y j) = inner ℝ (y i) (y j) := by
  exact ((realize y).inner_map_map (point y i) (point y j)).symm.trans
    (by rw [realize_point, realize_point])

theorem point_eq_iff (y : I → H) (i j : I) : point y i = point y j ↔ y i = y j := by
  constructor
  · intro h
    simpa only [realize_point] using congrArg (realize y) h
  · intro h
    exact congrArg (chart y) (show lifted y i = lifted y j from Subtype.ext h)

theorem point_injective_iff (y : I → H) : Function.Injective (point y) ↔ Function.Injective y := by
  simp only [Function.Injective, point_eq_iff]

def subspaceSites (y : I → H) (U : Finset I) : Finset (span y) := U.image (lifted y)

def coordinateSites (y : I → H) (U : Finset I) : Finset (EuclideanSpace ℝ (Fin (dimension y))) :=
  U.image (point y)

theorem coordinateSites_image (y : I → H) (U : Finset I) :
    coordinateSites y U = (subspaceSites y U).image (chart y) := by
  unfold coordinateSites subspaceSites
  rw [Finset.image_image]
  rfl

theorem coordinateSites_nonempty (y : I → H) (U : Finset I) (hU : U.Nonempty) :
    (coordinateSites y U).Nonempty := hU.image _

omit [Fintype I] in
theorem subspaceSites_nonempty (y : I → H) (U : Finset I) (hU : U.Nonempty) :
    (subspaceSites y U).Nonempty := hU.image _

#print axioms chart
#print axioms realize_point
#print axioms point_dist
#print axioms point_inner
#print axioms point_eq_iff
#print axioms coordinateSites_image

end Paper7.FiniteHilbertChart
