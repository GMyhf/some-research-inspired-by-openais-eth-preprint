import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Variable-side entries of a compact incidence contraction

The quantification is over all declared variables in the group,
including those with incidence multiplicity zero. This does not use
division, so it remains valid in the actual finite Jet coefficient ring.
-/
namespace SharpETH.Compact
open scoped BigOperators

theorem supersets_card {V : Type} [DecidableEq V] (U S : Finset V)
    (hS : S ⊆ U) :
    (U.powerset.filter (fun A => S ⊆ A)).card = 2^(U.card-S.card) := by
  have he : (U \ S).powerset.image (fun A => A ∪ S) =
      U.powerset.filter (fun A => S ⊆ A) := by
    ext A
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact ⟨Finset.union_subset (hX.trans Finset.sdiff_subset) hS, Finset.subset_union_right⟩
    · rintro ⟨hA,hSA⟩
      refine ⟨A \ S, ?_, ?_⟩
      · exact Finset.sdiff_subset_sdiff hA (Finset.Subset.refl _)
      · exact Finset.sdiff_union_of_subset hSA
  rw [← he, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_sdiff_of_subset hS]
  intro A hA B hB h
  change A ∪ S = B ∪ S at h
  have hA' := Finset.mem_powerset.mp hA
  have hB' := Finset.mem_powerset.mp hB
  ext v
  constructor
  · intro hv
    have hv' : v ∈ A ∪ S := Finset.mem_union_left _ hv
    rw [h] at hv'
    exact (Finset.mem_union.mp hv').resolve_right (Finset.mem_sdiff.mp (hA' hv)).2
  · intro hv
    have hv' : v ∈ B ∪ S := Finset.mem_union_left _ hv
    rw [← h] at hv'
    exact (Finset.mem_union.mp hv').resolve_right (Finset.mem_sdiff.mp (hB' hv)).2

/-- Exact projection multiplicities: repeated selected incidences at the
same variable require its bit once; absent declared variables are free. -/
theorem variable_entry {V I R : Type} [DecidableEq V] [CommSemiring R]
    (U : Finset V) (C : Finset I) (var : I → V)
    (h : ∀ i ∈ C, var i ∈ U) :
    (∑ A ∈ U.powerset, ∏ i ∈ C, (if var i ∈ A then (1:R) else 0)) =
      (2:R)^(U.card-(C.image var).card) := by
  have he (A : Finset V) : (∏ i ∈ C, (if var i ∈ A then (1:R) else 0)) =
      if C.image var ⊆ A then (1:R) else 0 := by
    rw [Finset.prod_boole]
    congr 1
    exact propext Finset.image_subset_iff.symm
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hS : C.image var ⊆ U := Finset.image_subset_iff.mpr h
  simp only [Finset.sum_const, nsmul_one, supersets_card U (C.image var) hS,
    Nat.cast_pow, Nat.cast_ofNat]

#print axioms supersets_card
#print axioms variable_entry
end SharpETH.Compact
