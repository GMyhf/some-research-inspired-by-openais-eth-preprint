import Paper7.MainDifferences
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Boolean differences factor across disjoint incidence scopes

This provides the local factorization used at the test side of an
Appendix D tensor. The proof is a finite change of indexing and does
not use division in the coefficient ring.
-/
namespace SharpETH.Compact
open scoped BigOperators
open Paper7.MainDifferences
variable {I R : Type} [DecidableEq I] [CommRing R]

private theorem intersect_union_left {A B E F : Finset I} (hA : A ⊆ E) (hB : B ⊆ F)
    (hd : Disjoint E F) : (A ∪ B) ∩ E = A := by
  ext i
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h,hi⟩
    rcases h with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hd hi (hB h)).elim
  · exact fun h => ⟨Or.inl h, hA h⟩

private theorem union_index {E F : Finset I} (_hd : Disjoint E F) :
    (E.powerset ×ˢ F.powerset).image (fun Q => Q.1 ∪ Q.2) = (E ∪ F).powerset := by
  ext A
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact Finset.union_subset_union ha hb
  · intro hA
    refine ⟨(A ∩ E, A ∩ F), ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
    exact Finset.inter_union_distrib_left A E F |>.symm.trans (Finset.inter_eq_left.mpr hA)

private theorem sdiff_union_piece {A B E F : Finset I} (_hA : A ⊆ E) (hB : B ⊆ F)
    (hd : Disjoint E F) : ((E ∪ F) \ (A ∪ B)) ∩ E = E \ A := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, not_or]
  constructor
  · rintro ⟨⟨_,hNA,_⟩,hE⟩
    exact ⟨hE,hNA⟩
  · rintro ⟨hE,hNA⟩
    exact ⟨⟨Or.inl hE,hNA,fun hB' => Finset.disjoint_left.mp hd hE (hB hB')⟩,hE⟩

theorem difference_union (E F : Finset I) (hd : Disjoint E F) (f g : Finset I → R) :
    diff (E ∪ F) (fun A => f (A ∩ E) * g (A ∩ F)) = diff E f * diff F g := by
  unfold diff
  rw [← union_index hd, Finset.sum_image, Finset.sum_product, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro A hA
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B hB
    have ha := Finset.mem_powerset.mp hA
    have hb := Finset.mem_powerset.mp hB
    have hab : Disjoint A B := Disjoint.mono ha hb hd
    simp only [sdiff_union_piece ha hb hd, Finset.card_union_of_disjoint hab, pow_add]
    have hright : ((E ∪ F) \ (A ∪ B)) ∩ F = F \ B := by
      rw [Finset.union_comm E F, Finset.union_comm A B]
      exact sdiff_union_piece hb ha hd.symm
    rw [hright]
    ring
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' he
    rcases Finset.mem_product.mp h with ⟨ha,hb⟩
    rcases Finset.mem_product.mp h' with ⟨hc,hh⟩
    change a ∈ E.powerset at ha
    change b ∈ F.powerset at hb
    change c ∈ E.powerset at hc
    change d ∈ F.powerset at hh
    change a ∪ b = c ∪ d at he
    have h₁ : a = c := by
      rw [← intersect_union_left (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb) hd, he,
        intersect_union_left (Finset.mem_powerset.mp hc) (Finset.mem_powerset.mp hh) hd]
    have h₂ : b = d := by
      rw [← intersect_union_left (Finset.mem_powerset.mp hb) (Finset.mem_powerset.mp ha) hd.symm,
        Finset.union_comm b a, he, Finset.union_comm c d,
        intersect_union_left (Finset.mem_powerset.mp hh) (Finset.mem_powerset.mp hc) hd.symm]
    exact Prod.ext h₁ h₂

#print axioms difference_union
end SharpETH.Compact

