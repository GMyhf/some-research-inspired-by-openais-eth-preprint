import Paper7.AlgebraAdaptiveFourBranch
import Paper7.AlgebraSourceFourOriginal

/-! Every pure arc outside the actual forced-zero set is an incomplete
bundle and therefore has one of the very same selected unread copies. -/
namespace Paper7.AdaptivePureArcs
open Finset CopyCuts TourSampling AdaptiveUnreadCopies
  PermissionBundleFrame PermissionPhysicalSecret PermissionEligiblePins
  PermissionSecretSurvivors PermissionPureVertices PermissionSecretTour CycleCompletion
open scoped Classical BigOperators
variable {N K : ℕ}

theorem vertex_pure (B : Finset (Fin N)) (i : Fin (Fintype.card (Pure B))) : vertices B i ∉ B :=
  ((Fintype.equivFin (Pure B)).symm i).property

theorem untouched (B : Finset (Fin N)) (a : Arrow (Fin (Fintype.card (Pure B)))) :
    arcs B a ∉ touching (physical N) B := by
  intro hit
  rcases (mem_filter.mp hit).2 with h|h
  · exact vertex_pure B (a false) h
  · exact vertex_pure B (a true) h

theorem available (s : Frame (Edge N) K) (z : Spanning (Fin N)) (B : Finset (Fin N))
    (reserved : avoided s z ⊆ B) (a : Arrow (Fin (Fintype.card (Pure B))))
    (safe : physical N (arcs B a) ∉ prohibited s z) :
    arcs B a ∈ (eligible (physical N) s B).image Prod.fst := by
  let e := arcs B a
  have open_ : e ∉ closed s := by
    intro full
    cases bit : law (physical N) z e with
    | false =>
      exact safe (mem_map.mpr ⟨e,mem_filter.mpr ⟨full,by simp [bit]⟩,rfl⟩)
    | true =>
      have comp : physical N e ∈ compelled s z := mem_map.mpr ⟨e,mem_filter.mpr ⟨full,bit⟩,rfl⟩
      have no := (contains_compelled z (prohibited s z) (compelled s z) (physical N e) comp).1
      have present : (physical N e).val.1 ∈ avoided s z := no
      exact vertex_pure B (a false) (reserved present)
  let j := unread s e open_
  have original : (e,j) ∈ eligible (physical N) s B :=
    mem_filter.mpr ⟨mem_univ _,unread_spec s e open_,open_,untouched B a⟩
  exact mem_image.mpr ⟨(e,j),original,rfl⟩

#print axioms vertex_pure
#print axioms untouched
#print axioms available
end Paper7.AdaptivePureArcs
