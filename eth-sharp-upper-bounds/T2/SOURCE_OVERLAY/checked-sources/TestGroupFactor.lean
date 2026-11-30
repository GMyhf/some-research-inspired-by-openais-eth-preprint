import LocalDifferences
import SparseIncidence

/-!
# Tensor test-side coefficient factorization

The local primitive is applied only to the incidences in one test,
and the resulting finite-precision coefficients are multiplied.
-/
set_option maxHeartbeats 1000000
namespace SharpETH.Compact
open scoped BigOperators
open Paper7.MainDifferences
variable {I T R : Type} [DecidableEq I] [DecidableEq T] [CommRing R]

private theorem difference_congr {S : Finset I} {f g : Finset I → R}
    (h : ∀ A ⊆ S, f A = g A) : diff S f = diff S g := by
  unfold diff
  exact Finset.sum_congr rfl fun D _ => congrArg _ (h (S \ D) Finset.sdiff_subset)

omit [DecidableEq I] in
private theorem scope_disjoint {bucket : I → T} (S : Finset I) (i : T) :
    Disjoint (blockSupport bucket S i) (S.filter (fun j => bucket j ≠ i)) := by
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  exact (Finset.mem_filter.mp hj').2 ((mem_blockSupport ..).mp hj).2

theorem difference_partition (s : Finset T) (bucket : I → T) (S : Finset I)
    (cover : ∀ j ∈ S, bucket j ∈ s) (f : T → Finset I → R) :
    diff S (fun A => ∏ i ∈ s, f i (blockSupport bucket A i)) =
      ∏ i ∈ s, diff (blockSupport bucket S i) (f i) := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun j hj => Finset.notMem_empty _ (cover j hj)
    subst S
    simp [diff]
  | @insert i s hi ih =>
    let E := blockSupport bucket S i
    let F := S.filter (fun j => bucket j ≠ i)
    have hE : E ∪ F = S := by
      ext j
      simp only [E,F,Finset.mem_union,mem_blockSupport,Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hj => (em (bucket j = i)).elim (fun h => Or.inl ⟨hj,h⟩) (fun h => Or.inr ⟨hj,h⟩)⟩
    have hcover : ∀ j ∈ F, bucket j ∈ s := by
      intro j hj
      have h := Finset.mem_filter.mp hj
      exact (Finset.mem_insert.mp (cover j h.1)).resolve_left h.2
    have hlocal (j : T) (hj : j ∈ s) : blockSupport bucket F j = blockSupport bucket S j := by
      ext x
      simp only [F,mem_blockSupport,Finset.mem_filter]
      exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,
        fun hh => ⟨⟨hh.1,fun he => hi ((hh.2.symm.trans he) ▸ hj)⟩,hh.2⟩⟩
    rw [Finset.prod_insert hi]
    calc
      _ = diff (E ∪ F) (fun A =>
          f i (A ∩ E) * ∏ j ∈ s, f j (blockSupport bucket (A ∩ F) j)) := by
        rw [hE]
        apply difference_congr
        intro A hA
        rw [Finset.prod_insert hi]
        have hl : A ∩ E = blockSupport bucket A i := by
          ext x
          simp only [E,Finset.mem_inter,mem_blockSupport]
          exact ⟨fun hh => ⟨hh.1,hh.2.2⟩,fun hh => ⟨hh.1,hA hh.1,hh.2⟩⟩
        rw [hl]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        apply congrArg (f j)
        ext x
        simp only [F,Finset.mem_inter,mem_blockSupport,Finset.mem_filter]
        exact ⟨fun hh =>
          ⟨⟨hh.1,hA hh.1,fun he => hi ((hh.2.symm.trans he) ▸ hj)⟩,hh.2⟩,
          fun hh => ⟨hh.1.1,hh.2⟩⟩ 
      _ = diff E (f i) * diff F (fun A => ∏ j ∈ s, f j (blockSupport bucket A j)) :=
        difference_union E F (scope_disjoint S i) (f i) (fun A : Finset I => ∏ j ∈ s, f j (blockSupport bucket A j))
      _ = _ := by
        rw [ih F hcover]
        congr 1
        exact Finset.prod_congr rfl (fun j hj => congrArg (diff · (f j)) (hlocal j hj))

#print axioms difference_partition
end SharpETH.Compact




