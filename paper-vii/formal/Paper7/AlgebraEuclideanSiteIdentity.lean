import Paper7.AlgebraEuclideanWidthSupport

/-! Exact identities for the original labelled opposite-coordinate sites. -/

namespace Paper7.EuclideanGaussianBridge

variable (E : Type*) [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- Every original labelled endpoint has a distinct site. -/
theorem original_sites_injective :
    Function.Injective (fun t : E × Bool => EuclideanCuts.site t.1 t.2) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  have he : e = f := by
    by_contra hef
    have hh := congrArg (fun u : EuclideanCuts.Space E => u e) h
    cases b <;> cases c <;>
      simp [EuclideanCuts.site, EuclideanSpace.single_apply, hef] at hh
  subst f
  have hh := congrArg (fun u : EuclideanCuts.Space E => u e) h
  cases b <;> cases c
  · rfl
  · norm_num [EuclideanCuts.site, EuclideanSpace.single_apply] at hh
  · norm_num [EuclideanCuts.site, EuclideanSpace.single_apply] at hh
  · rfl

/-- There are exactly two sites for each original edge, including when there
are no edges. -/
theorem terminalSites_card : (terminalSites E).card = 2 * Fintype.card E := by
  classical
  unfold terminalSites
  rw [Finset.card_image_of_injective _ (original_sites_injective E)]
  simp [Fintype.card_prod, Nat.mul_comm]

theorem terminalSites_card_two_le [Nonempty E] : 2 ≤ (terminalSites E).card := by
  rw [terminalSites_card]
  have := Fintype.card_pos (α := E)
  omega

/-- The distance between the two ends of every original edge is exactly two. -/
theorem original_opposite_dist (e : E) :
    dist (EuclideanCuts.site e false) (EuclideanCuts.site e true) = 2 := by
  norm_num [EuclideanCuts.site, EuclideanSpace.dist_single_same, Real.dist_eq]

#print axioms original_sites_injective
#print axioms terminalSites_card
#print axioms original_opposite_dist

end Paper7.EuclideanGaussianBridge
