import Paper7.MainDifferences

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open Paper7
open scoped BigOperators

def mapSubsets {A B : Type} (e : A ↪ B) : Finset A ↪ Finset B :=
  ⟨Finset.map e,Finset.map_injective e⟩

theorem mapped_powerset {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (S : Finset A) :
    S.powerset.map (mapSubsets e)=(S.map e).powerset := by
  ext Q
  rw [Finset.mem_map,Finset.mem_powerset]
  constructor
  · rintro ⟨R,h,rfl⟩
    exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp h)
  · intro h
    let R := S.filter (fun u=>e u∈Q)
    refine ⟨R,Finset.mem_powerset.mpr (Finset.filter_subset ..),?_⟩
    change R.map e=Q
    ext v
    constructor
    · intro j
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp j
      exact (Finset.mem_filter.mp hx).2
    · intro j
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp (h j)
      exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,j⟩,rfl⟩

/-- Reindex a signed native Möbius sum through an exact incidence
embedding, including the same cardinality of each signed term. -/
theorem diff_map {A B R : Type} [DecidableEq A] [DecidableEq B] [CommRing R]
    (e : A ↪ B) (S : Finset A) (f : Finset B→R) :
    MainDifferences.diff S (fun T=>f (T.map e)) =
      MainDifferences.diff (S.map e) f := by
  unfold MainDifferences.diff
  rw [←mapped_powerset,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro Q _
  change (-1:R)^Q.card*f ((S \ Q).map e)=(-1:R)^(Q.map e).card*f (S.map e \ Q.map e)
  rw [Finset.card_map,Finset.map_sdiff]

#print axioms mapped_powerset
#print axioms diff_map
end SharpETH.Compact.NativeSourceCount
