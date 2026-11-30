import Paper7.AlgebraEuclideanPrice
import Paper7.ExternalTwoSiteMatrix

/-! Merge the ordinary summands at each repeated cut, add all their
ranks, and transport this inclusion of sum classes to the border. -/

noncomputable section

namespace Paper7.EuclideanCuts

open scoped BigOperators Classical

variable {V E K : Type*} [Fintype E] [DecidableEq E] [Field K]
    {A J : Type} [Fintype A] [Fintype J]

def fiberRank (assign : J → A) (cost : J → ℕ) (a : A) : ℕ :=
  ∑ j : {j // assign j = a}, cost j.val

theorem merge_cuts (p : E → Bool → V) (q : E → ℕ) (cuts : A → V → Bool)
    (assign : J → A) (cost : J → ℕ) :
    sumClass (K := K) p q (fun j => cuts (assign j)) cost ⊆ sumClass p q cuts (fiberRank assign cost) := by
  rintro T ⟨Y,ranks,eq⟩
  let merged (a : A) : Tensor q K := ∑ j : {j // assign j = a}, Y j.val
  refine ⟨merged,?_,eq.trans (Fintype.sum_fiberwise assign Y).symm⟩
  intro a
  let o := cutOwner p (cuts a)
  have reshape : cutMatrix q o (merged a) =
      ∑ j : {j // assign j = a}, cutMatrix q o (Y j.val) := by
    ext l r
    simp [merged,cutMatrix,Matrix.sum_apply,Finset.sum_apply]
  change (cutMatrix q o (merged a)).rank ≤ _
  rw [reshape]
  apply (ExternalPrice.TwoSite.finite_sum_rank Finset.univ (fun j : {j // assign j = a} =>
    cutMatrix q o (Y j.val))).trans
  apply Finset.sum_le_sum
  intro j _
  change (cutMatrix q (cutOwner p (cuts a)) (Y j.val)).rank ≤ cost j.val
  have bound : (cutMatrix q (cutOwner p (cuts (assign j.val))) (Y j.val)).rank ≤
      cost j.val := ranks j.val
  rw [j.property] at bound
  exact bound

theorem merge_cut_border (p : E → Bool → V) (q : E → ℕ) (cuts : A → V → Bool)
    (assign : J → A) (cost : J → ℕ) (cap : A → ℕ)
    (paid : ∀ a, fiberRank assign cost a ≤ cap a) {T : Tensor q K}
    (border : Border (sumClass p q (fun j => cuts (assign j)) cost) T) :
    Border (sumClass p q cuts cap) T := by
  intro g zero
  apply border g
  intro Y hY
  obtain ⟨terms,ranks,eq⟩ := merge_cuts p q cuts assign cost hY
  exact zero Y ⟨terms,fun a => (ranks a).trans (paid a),eq⟩

/-- An identically zero slot may be removed from every approximating
ordinary sum before taking the Zariski closure. The other costs and cuts
retain their original labels. -/
theorem discard_zero_border (p : E → Bool → V) (q : E → ℕ) (cuts : J → V → Bool)
    (cost : J → ℕ) (keep : J → Prop) [DecidablePred keep] (Z : Set (Tensor q K))
    (source : ∀ z ∈ Z, ∃ Y : J → Tensor q K,
      (∀ j, (cutMatrix q (cutOwner p (cuts j)) (Y j)).rank ≤ cost j) ∧
      (∀ j, ¬ keep j → Y j = 0) ∧ z = ∑ j,Y j) {T : Tensor q K} (border : Border Z T) :
    Border (sumClass p q (fun i : {j // keep j} => cuts i.val) (fun i => cost i.val)) T := by
  intro test vanishes
  apply border test
  intro z hz
  obtain ⟨Y,ranks,zero,eq⟩ := source z hz
  apply vanishes z
  refine ⟨fun i => Y i.val,fun i => ranks i.val,?_⟩
  rw [eq,← Fintype.sum_subtype_add_sum_subtype keep Y]
  have gone : ∑ i : {j // ¬ keep j}, Y i.val = 0 := Finset.sum_eq_zero fun i _ => zero i.val i.property
  rw [gone,add_zero]

#print axioms merge_cuts
#print axioms merge_cut_border
#print axioms discard_zero_border

end Paper7.EuclideanCuts
