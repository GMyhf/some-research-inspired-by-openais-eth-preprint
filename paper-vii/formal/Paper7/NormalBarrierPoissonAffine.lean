import Paper7.NormalBarrierPoissonSchedule
import Paper7.NormalBarrierPoissonMarks

/-! The source's independent-Poisson route selects one actual support
list before any affine relabeling. The original suffix zeros and the
unique original word in the selected bucket are conclusions. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset WitnessSampling
open scoped BigOperators Classical

variable {V : Type} [DecidableEq V]

def goodSuffix (A : Finset V) : Finset (Parts A) :=
  univ.filter (fun s=>A.card≤2*(A\s.val).card)

theorem good_suffix_card (A : Finset V) :
    (goodSuffix A).card=(majorityZeros A A).card := by
  have image : (goodSuffix A).image Subtype.val=majorityZeros A A := by
    ext s
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩:=mem_image.mp h
      exact mem_filter.mpr ⟨k.property,(mem_filter.mp hk).2⟩
    · intro h
      exact mem_image.mpr ⟨⟨s,(mem_filter.mp h).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩
  rw [←image,card_image_of_injective _ Subtype.val_injective]

theorem good_suffix_half (A : Finset V) :
    Fintype.card (Parts A)≤2*(goodSuffix A).card := by
  rw [Fintype.card_coe,card_powerset,good_suffix_card]
  exact at_least_half A A (subset_refl _)

local instance (w : ℕ) : Fintype (Affine w) := Fintype.ofInjective affineCode (code_injective w)

theorem affine_list (w : ℕ) (large : 256≤w) :
    let A:=suffix w (schedule w large).1
    ∃W : Finset (Finset (Fin w)),W.Nonempty ∧ W.card≤2*w^3 ∧
      ∀e : Affine w,∃j⊆Aᶜ,∃s⊆A,A.card≤2*(A.card-s.card) ∧
        ∀k⊆A,(relabel e).symm (j∪k)∈W ↔ k=s := by
  let A:=suffix w (schedule w large).1
  let n:=2^prefixLength w
  have jp : Nonempty (Parts Aᶜ) := ⟨⟨∅,empty_mem_powerset _⟩⟩
  have sp : Nonempty (Parts A) := ⟨⟨∅,empty_mem_powerset _⟩⟩
  have buckets : Fintype.card (Parts Aᶜ)=n := by
    rw [Fintype.card_coe,card_powerset]
    exact congrArg (fun a=>2^a) (suffix_counts w (schedule w large).1).1
  obtain ⟨W,ne,size,all⟩:=family_list n (Nat.one_le_two_pow) buckets
    (fun e : Affine w=>(relabel e).trans (cut A))
    (fun _ _=>goodSuffix A) (fun _ _=>good_suffix_half A) (affine_room w large)
  refine ⟨W,ne,size.trans (schedule w large).2.2,?_⟩
  intro e
  obtain ⟨j,s,good,one⟩:=all e
  have hj:=mem_powerset.mp j.property
  have hs:=mem_powerset.mp s.property
  have zeros : A.card≤2*(A.card-s.val.card) := by
    have h:=(mem_filter.mp good).2
    rwa [card_sdiff_of_subset hs] at h
  refine ⟨j.val,hj,s.val,hs,zeros,?_⟩
  intro k hk
  exact (one ⟨k,mem_powerset.mpr hk⟩).trans Subtype.ext_iff

#print axioms affine_list

end Paper7.NormalBarrier.WitnessPoisson
end
