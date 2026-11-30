import Paper7.NormalBarrierSingletons
import Paper7.NormalBarrierDegree

/-! Restrict a sparse ANF by any two sets of pinned bits. Surviving
coefficients are grouped by the remaining monomial support, equal
supports are summed, and any cancellations are removed. A real bounded
test using only the predicate at restricted input points decides whether
an accepting completion exists. -/

namespace Paper7.NormalBarrier
open scoped BigOperators
open CapacityPatternsFinite

variable {V R:Type*} [DecidableEq V] [Fintype V] [AddCommGroup R] [DecidableEq R]

def pinned (Z O D:Finset V) := Z∪(D\O)

def live (T:Finset (Finset V)) (Z:Finset V) := T.filter (fun A => Disjoint A Z)

def remSupport (T:Finset (Finset V)) (Z O:Finset V) := (live T Z).image (fun A => A\O)

def remCoeff (T:Finset (Finset V)) (c:Finset V→R) (Z O a:Finset V) : R :=
  ∑A∈(live T Z).filter (fun A => A\O=a), c A

def remTerms (T:Finset (Finset V)) (c:Finset V→R) (Z O:Finset V) :=
  (remSupport T Z O).filter (fun a => remCoeff T c Z O a≠0)

omit [Fintype V] in
theorem rem_card (T:Finset (Finset V)) (c:Finset V→R) (Z O:Finset V) :
    (remTerms T c Z O).card≤T.card :=
  (Finset.card_filter_le ..).trans (Finset.card_image_le.trans (Finset.card_filter_le ..))

omit [Fintype V] in
theorem pinned_eval (T:Finset (Finset V)) (c:Finset V→R) (Z O D:Finset V) :
    moment (remTerms T c Z O) (remCoeff T c Z O) D=moment T c (pinned Z O D) := by
  have cut (A:Finset V) : Disjoint (A\O) D ↔ Disjoint A (D\O) := by
    simp only [Finset.disjoint_left]
    constructor
    · intro h i hi hd
      exact h (Finset.mem_sdiff.mpr ⟨hi,(Finset.mem_sdiff.mp hd).2⟩) (Finset.mem_sdiff.mp hd).1
    · intro h i hi hd
      exact h (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mpr ⟨hd,(Finset.mem_sdiff.mp hi).2⟩)
  have support (a) (ha:a∈live T Z) : a\O∈remSupport T Z O := Finset.mem_image_of_mem _ ha
  have merge : moment (remTerms T c Z O) (remCoeff T c Z O) D=
      ∑a∈remSupport T Z O,∑A∈(live T Z).filter (fun A => A\O=a),if Disjoint (A\O) D then c A else 0 := by
    simp only [moment,remTerms,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases d:Disjoint a D
    · simp only [d,if_true]
      have h : (∑A∈live T Z,if A\O=a then if Disjoint (A\O) D then c A else 0 else 0)=remCoeff T c Z O a := by
        unfold remCoeff; rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro A _
        by_cases e:A\O=a <;> simp [e,d]
      rw [h]; split <;> simp_all
    · simp only [d,if_false,ite_self]
      symm; apply Finset.sum_eq_zero
      intro A _
      by_cases e:A\O=a <;> simp [e,d]
  rw [merge,Finset.sum_fiberwise_of_maps_to support]
  unfold live moment pinned
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h:Disjoint A Z <;> simp [Finset.disjoint_union_right,h,cut]

def possible (f:Finset V→R) (Z O:Finset V) := ∃E:Finset V,Z⊆E ∧ Disjoint E O ∧ f E≠0

noncomputable def test (t:ℕ) (f:Finset V→R) (Z O:Finset V) : Bool :=
  (informationSet V (min (Fintype.card V) (Nat.log 2 t))).toList.any (fun D => decide (f (pinned Z O D)≠0))

theorem test_correct (T:Finset (Finset V)) (c:Finset V→R) (t:ℕ) (cap:T.card≤t) (Z O:Finset V) (dis:Disjoint Z O) :
    test t (moment T c) Z O=true ↔ possible (moment T c) Z O := by
  classical
  constructor
  · intro hit
    obtain ⟨D,_,nz⟩ := List.any_eq_true.mp hit
    have nz' := of_decide_eq_true nz
    exact ⟨pinned Z O D,Finset.subset_union_left,Finset.disjoint_union_left.mpr
      ⟨dis,Finset.sdiff_disjoint⟩,nz'⟩
  · intro ⟨E,z,e,nz⟩
    have eq : pinned Z O E=E := by
      unfold pinned
      rw [Finset.sdiff_eq_self_of_disjoint e,Finset.union_eq_right.mpr z]
    have non : (remTerms T c Z O).Nonempty := by
      by_contra! empty
      have zero : remTerms T c Z O=∅ := Finset.not_nonempty_iff_eq_empty.mp empty
      have val := pinned_eval T c Z O E
      rw [eq,zero] at val
      simp [moment] at val
      exact nz val.symm
    obtain ⟨D,h,n⟩ := sparse_radius (remTerms T c Z O) (remCoeff T c Z O) t non
      (fun _ ha => (Finset.mem_filter.mp ha).2) ((rem_card T c Z O).trans cap)
    exact List.any_eq_true.mpr ⟨D,Finset.mem_toList.mpr h,decide_eq_true (fun eq => n ((pinned_eval T c Z O D).trans eq))⟩

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.pinned_eval
#print axioms Paper7.NormalBarrier.test_correct
