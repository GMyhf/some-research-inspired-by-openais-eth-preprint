import Paper7.DNNFNiceData

/-! Derive decomposable transition ownership from ordinary running-intersection
facts for bag sets. No DNNF or compiled-gate hypothesis occurs in Geometry. -/

namespace Paper7.DNNF

variable {V : Type} [DecidableEq V] {N : ℕ}

def BagStep.below (rec : I→Finset V) : BagStep V I → Finset V
  | .leaf => ∅
  | .pass j => rec j
  | .forget _ j => rec j
  | .join j z => rec j∪rec z

def Nice.below (T : Nice V N) (i : Fin N) : Finset V :=
  T.bag i ∪ (T.step i).below (fun j => T.below (down i j))
termination_by i.val
decreasing_by exact j.isLt

/-- Intersection of two child regions passes through a join bag; a variable
seen in a pass parent and its child's subtree appears in the child bag. These
are local running-intersection conditions on the actual variable occurrences. -/
def Nice.Geometry (T : Nice V N) : Prop := ∀ i, match T.step i with
  | .leaf => True
  | .pass j => T.bag (down i j)⊆T.bag i ∧
      T.bag i ∩ T.below (down i j) ⊆ T.bag (down i j)
  | .forget v j => T.bag (down i j)=insert v (T.bag i) ∧ v∉T.bag i
  | .join j z => T.bag (down i j)=T.bag i ∧ T.bag (down i z)=T.bag i ∧
      T.below (down i j)∩T.below (down i z)⊆T.bag i

theorem Nice.bag_below (T : Nice V N) (i : Fin N) : T.bag i⊆T.below i := by
  rw [Nice.below.eq_1 T i]
  exact Finset.subset_union_left

theorem Nice.owned_below (T : Nice V N) (geo : T.Geometry) (i : Fin N) :
    T.owned i ⊆ T.below i \ T.bag i := by
  have hg := geo i
  rw [Nice.owned.eq_1 T i,Nice.below.eq_1 T i]
  cases h : T.step i with
  | leaf => exact Finset.empty_subset _
  | pass j =>
    simp only [h] at hg
    intro u hu
    obtain ⟨below,out⟩ := Finset.mem_sdiff.mp (T.owned_below geo (down i j) hu)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ below,fun hv => out (hg.2 (Finset.mem_inter.mpr ⟨hv,below⟩))⟩
  | forget v j =>
    simp only [h] at hg
    intro u hu
    rcases Finset.mem_insert.mp hu with hEq | hu
    · subst u
      have leafBag : v∈T.bag (down i j) := hg.1.symm ▸ Finset.mem_insert_self _ _
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (T.bag_below _ leafBag),hg.2⟩
    · obtain ⟨below,out⟩ := Finset.mem_sdiff.mp (T.owned_below geo (down i j) hu)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ below,fun hv => out (hg.1.symm ▸ Finset.mem_insert_of_mem hv)⟩
  | join j z =>
    simp only [h] at hg
    intro u hu
    rcases Finset.mem_union.mp hu with hl | hr
    · obtain ⟨below,out⟩ := Finset.mem_sdiff.mp (T.owned_below geo (down i j) hl)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ below),hg.1 ▸ out⟩
    · obtain ⟨below,out⟩ := Finset.mem_sdiff.mp (T.owned_below geo (down i z) hr)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_right _ below),hg.2.1 ▸ out⟩
termination_by i.val
decreasing_by all_goals first | exact j.isLt | exact z.isLt

theorem Nice.valid_of_geometry (T : Nice V N) (geo : T.Geometry) : T.Valid := by
  intro i
  have hg := geo i
  cases h : T.step i with
  | leaf => trivial
  | pass j => simp only [h] at hg; exact hg.1
  | forget v j =>
    simp only [h] at hg
    refine ⟨by rw [hg.1],fun hv => ?_⟩
    have out := (Finset.mem_sdiff.mp (T.owned_below geo (down i j) hv)).2
    rw [hg.1] at out
    exact out (Finset.mem_insert_self _ _)
  | join j z =>
    simp only [h] at hg
    refine ⟨by rw [hg.1],by rw [hg.2.1],Finset.disjoint_left.mpr ?_⟩
    intro u hl hr
    obtain ⟨pl,out⟩ := Finset.mem_sdiff.mp (T.owned_below geo (down i j) hl)
    obtain ⟨pr,_⟩ := Finset.mem_sdiff.mp (T.owned_below geo (down i z) hr)
    rw [hg.1] at out
    exact out (hg.2.2 (Finset.mem_inter.mpr ⟨pl,pr⟩))

end Paper7.DNNF

#print axioms Paper7.DNNF.Nice.owned_below
#print axioms Paper7.DNNF.Nice.valid_of_geometry
