import Paper7.EuclideanPlacedPrices
import Paper7.AlgebraEuclideanSiteIdentity
import Paper7.AlgebraFiniteHilbertChart

/-! The same cited width yields the exact Gaussian premium of the opposite
coordinate terminals and the Gaussian integral on each physical support's
finite span. -/

noncomputable section

namespace Paper7.CitedEuclidean

open MeasureTheory FiniteHilbertChart EuclideanGaussianBridge
open scoped Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

universe u v w

private theorem reindexed_gaussian {D : Type u} {B : Type v} [Fintype D] [Fintype B]
    (e : D ≃ B) (S : Finset (EuclideanSpace ℝ D)) (nonempty : S.Nonempty) :
    let Q := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    (∫ z, (S.image Q).sup' (nonempty.image _) (fun a => inner ℝ (WithLp.toLp 2 z) a)
      ∂EuclideanGaussian.law B) =
    ∫ z, S.sup' nonempty (fun a => inner ℝ (WithLp.toLp 2 z) a) ∂EuclideanGaussian.law D := by
  let Q := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let m := MeasurableEquiv.piCongrLeft (fun _ : B => ℝ) e
  have preserve : MeasurePreserving m (EuclideanGaussian.law D) (EuclideanGaussian.law B) :=
    measurePreserving_piCongrLeft (fun _ : B => ProbabilityTheory.gaussianReal 0 1) e
  have coords (z : D → ℝ) : WithLp.toLp 2 (m z) = Q (WithLp.toLp 2 z) := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    change m z (e i) = z (e.symm (e i))
    rw [MeasurableEquiv.piCongrLeft_apply_apply, e.symm_apply_apply]
  dsimp only
  rw [← preserve.integral_comp']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  change (S.image Q).sup' _ (fun a => inner ℝ (WithLp.toLp 2 (m z)) a) =
    S.sup' nonempty (fun a => inner ℝ (WithLp.toLp 2 z) a)
  refine (Finset.sup'_image (nonempty.image Q) (fun a => inner ℝ (WithLp.toLp 2 (m z)) a)).trans ?_
  rw [coords]
  simp only [Function.comp_def, LinearIsometryEquiv.inner_map_map]

/-- The finite Gaussian formula is independent of the type universe and
of the enumeration of the orthonormal coordinates. -/
theorem width_in_chart {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (W : Width.{u,v} G) {D : Type w} [Fintype D] (L : EuclideanSpace ℝ D →ₗᵢ[ℝ] G)
    (S : Finset (EuclideanSpace ℝ D)) (nonempty : S.Nonempty)
    (spans : Submodule.span ℝ (S : Set (EuclideanSpace ℝ D)) = ⊤) :
    W.value (S.image L) = Real.sqrt (2 * Real.pi) *
      ∫ z, S.sup' nonempty (fun a => inner ℝ (WithLp.toLp 2 z) a) ∂EuclideanGaussian.law D := by
  let B := ULift.{v} (Fin (Fintype.card D))
  let e : D ≃ B := (Fintype.equivFin D).trans Equiv.ulift.symm
  let Q := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let S' := S.image Q
  let L' := L.comp Q.symm.toLinearIsometry
  have sites : S'.image L' = S.image L := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z _
    change L (Q.symm (Q z)) = L z
    rw [Q.symm_apply_apply]
  have spans' : Submodule.span ℝ (S' : Set (EuclideanSpace ℝ B)) = ⊤ := by
    rw [Finset.coe_image]
    change Submodule.span ℝ (Q.toLinearEquiv.toLinearMap '' (S : Set _)) = ⊤
    rw [Submodule.span_image, spans, Submodule.map_top, LinearEquiv.range]
  rw [← sites]
  refine (W.gaussian (D := B) L' S' (nonempty.image _) spans').trans ?_
  exact congrArg (fun c : ℝ => Real.sqrt (2 * Real.pi) * c) (reindexed_gaussian e S nonempty)

theorem terminal_spans (E : Type*) [Fintype E] [DecidableEq E] :
    Submodule.span ℝ (terminalSites E : Set (EuclideanCuts.Space E)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun E ℝ).toBasis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨e,rfl⟩
  change (EuclideanSpace.basisFun E ℝ) e ∈ terminalSites E
  rw [EuclideanSpace.basisFun_apply]
  exact Finset.mem_image.mpr ⟨(e,true),Finset.mem_univ _,rfl⟩

theorem terminal_premium (E : Type*) [Fintype E] [DecidableEq E] [Nonempty E]
    (W : Width (EuclideanCuts.Space E)) :
    W.value (terminalSites E) = EuclideanGaussian.premium E := by
  let L : EuclideanCuts.Space E →ₗᵢ[ℝ] EuclideanCuts.Space E := LinearIsometry.id
  have fixed : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) L (terminalSites E) =
      terminalSites E := by ext x; simp [L]
  have formula := width_in_chart W L (terminalSites E) (terminalSites_nonempty E) (terminal_spans E)
  refine ((congrArg W.value fixed).symm.trans formula).trans ?_
  unfold EuclideanGaussian.premium
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (supportAt_toLp E)

/-- All sites span the finite coordinate space selected for them. -/
theorem entire_chart_spans {I : Type*} [Fintype I] (y : I → H) :
    Submodule.span ℝ (coordinateSites y Finset.univ : Set (EuclideanSpace ℝ (Fin (dimension y)))) = ⊤ := by
  have full : Submodule.span ℝ (Set.range (lifted y)) = ⊤ := by
    apply Submodule.map_injective_of_injective (span y).subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    rfl
  have given : (coordinateSites y Finset.univ : Set (EuclideanSpace ℝ (Fin (dimension y)))) =
      (chart y).toLinearEquiv.toLinearMap '' Set.range (lifted y) := by
    ext v
    simp [coordinateSites,point]
  rw [given, Submodule.span_image, full, Submodule.map_top, LinearEquiv.range]

/-- One physical support in its own span using finite, independent, standard
real Gaussian coordinates, including a zero-dimensional span. -/
def intrinsicGaussian {I : Type*} [Fintype I] (y : I → H) [Nonempty I] : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ z,
    (coordinateSites y Finset.univ).sup' (coordinateSites_nonempty y _ Finset.univ_nonempty)
      (fun s => inner ℝ (WithLp.toLp 2 z) s) ∂EuclideanGaussian.law (Fin (dimension y))

theorem full_width {I : Type*} [Fintype I] [Nonempty I] (W : Width H) (y : I → H) :
    W.value (Finset.univ.image y) = intrinsicGaussian y := by
  have image : (coordinateSites y Finset.univ).image (realize y) = Finset.univ.image y := by
    simp only [coordinateSites, Finset.image_image]
    exact Finset.image_congr fun i _ => realize_point y i
  have formula := width_in_chart W (realize y) (coordinateSites y Finset.univ)
    (coordinateSites_nonempty y _ Finset.univ_nonempty) (entire_chart_spans y)
  simpa only [image, intrinsicGaussian] using formula

def supportGaussian {I : Type*} (y : I → H) (U : Finset I) (hU : U.Nonempty) : ℝ := by
  letI : Nonempty U := hU.to_subtype
  exact intrinsicGaussian (fun i : U => y i.val)

theorem support_width {I : Type*} (W : Width H) (y : I → H) (U : Finset I) (hU : U.Nonempty) :
    W.value (U.image y) = supportGaussian y U hU := by
  letI : Nonempty U := hU.to_subtype
  have same : (Finset.univ : Finset U).image (fun i : U => y i.val) = U.image y := by
    ext v
    simp
  simpa only [supportGaussian, same] using full_width W (fun i : U => y i.val)

#print axioms width_in_chart
#print axioms terminal_premium
#print axioms entire_chart_spans
#print axioms support_width

end Paper7.CitedEuclidean
