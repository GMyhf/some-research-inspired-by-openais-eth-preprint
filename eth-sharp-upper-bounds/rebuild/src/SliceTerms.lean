import TrackedLocalCall

/-! Eliminate monomials not contained in the actual selected incidence
set and rename the others to its ordered local coordinates. This is a
semantic equation for preparing the local descriptor, not a physical
printer for the restriction, ordering or outer support code. -/
noncomputable section
namespace SharpETH.Compact.SliceTerms
open Paper7.MainDifferences
variable {U : Type} [DecidableEq U] {q : ℕ}

def localTerm (e : Fin q ↪ U) (T : Finset U) : Finset (Fin q) :=
  Finset.univ.filter (fun j => e j ∈ T)

def terms (e : Fin q ↪ U) (ts : List (Finset U)) : List (Finset (Fin q)) :=
  ts.filterMap fun T =>
    if T ⊆ Finset.univ.map e then some (localTerm e T) else none

theorem local_matches (e : Fin q ↪ U) (T : Finset U) (A : Finset (Fin q)) :
    T ⊆ A.map e ↔ T ⊆ Finset.univ.map e ∧ localTerm e T ⊆ A := by
  constructor
  · intro h
    refine ⟨h.trans (Finset.map_subset_map.mpr (Finset.subset_univ A)), ?_⟩
    · intro j hj
      have belong := (Finset.mem_filter.mp hj).2
      obtain ⟨k,hk,eq⟩ := Finset.mem_map.mp (h belong)
      exact e.injective eq ▸ hk
  · rintro ⟨fits, h⟩ x hx
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp (fits hx)
    exact Finset.mem_map.mpr ⟨j,h (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,eq.symm ▸ hx⟩),eq⟩

theorem local_monomialCount (e : Fin q ↪ U) (ts : List (Finset U)) (A : Finset (Fin q)) :
    monomialCount (terms e ts) A = monomialCount ts (A.map e) := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    by_cases h : T ⊆ Finset.univ.map e
    · have match_ : T ⊆ A.map e ↔ localTerm e T ⊆ A := (local_matches e T A).trans (and_iff_right h)
      by_cases hs : localTerm e T ⊆ A
      · have hx := match_.mpr hs
        simp [terms,h,hx,hs,monomialCount] at ih ⊢
        exact ih
      · have hx : ¬ T ⊆ A.map e := fun h => hs (match_.mp h)
        simp [terms,h,hx,hs,monomialCount] at ih ⊢
        exact ih
    · have hx : ¬ T ⊆ A.map e := fun hh => h ((local_matches e T A).mp hh).1
      simp [terms,h,hx,monomialCount] at ih ⊢
      exact ih

theorem local_terms_small (e : Fin q ↪ U) (ts : List (Finset U)) :
    (terms e ts).length ≤ ts.length := by
  exact List.length_filterMap_le _ _

#print axioms local_matches
#print axioms local_monomialCount
#print axioms local_terms_small
end SharpETH.Compact.SliceTerms