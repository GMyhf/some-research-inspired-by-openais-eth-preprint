import Paper7.NormalBarrierBalancedWitnessQuadraticChart
import Paper7.NormalBarrierBalancedWitnessPivots

/-! Genuine coordinate restrictions of an unrestricted ANF. Auxiliary
coordinates stay fixed as coordinates of the relation and are never mixed
with the selected original columns. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessRestriction
open QuadraticVerifier WitnessPivots
open scoped BigOperators Classical

variable {I J Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def sliced (c : WitnessPins.Coeff J) (p : I ↪ J) (P : Finset J) (s : Finset I) : F :=
  restrictCoeff c (Finset.univ.map p) P (s.map p)

omit [DecidableEq I] [Fintype J] in
theorem sliced_eval (c : WitnessPins.Coeff J) (p : I ↪ J) (P : Finset J) (z : Finset I) :
    anf (sliced c p P) z = anf c (z.map p ∪ (P \ Finset.univ.map p)) := by
  let embed := (Finset.mapEmbedding p).toEmbedding
  have sets : (z.map p).powerset=z.powerset.map embed := by
    ext C
    rw [Finset.mem_powerset,Finset.subset_map_iff,Finset.mem_map]
    constructor
    · rintro ⟨u,hu,rfl⟩; exact ⟨u,Finset.mem_powerset.mpr hu,rfl⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨u,Finset.mem_powerset.mp hu,rfl⟩
  rw [←restricted_anf c (Finset.univ.map p) P (z.map p) (Finset.map_subset_map.mpr (Finset.subset_univ z))]
  unfold anf
  rw [sets,Finset.sum_map]
  rfl

omit [DecidableEq I] in
theorem original_term (c : WitnessPins.Coeff J) (p : I ↪ J) (P : Finset J)
    {s : Finset I} (hit : s∈supportOf (sliced c p P)) :
    ∃ M ∈ supportOf c, M ∩ (Finset.univ.map p) = s.map p := by
  have val := (Finset.mem_filter.mp hit).2
  change restrictCoeff c (Finset.univ.map p) P (s.map p)≠0 at val
  obtain ⟨M,_,term⟩ := Finset.exists_ne_zero_of_sum_ne_zero val
  by_cases eql : M ∩ (Finset.univ.map p) = s.map p
  · exact ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [if_pos eql] using term⟩,eql⟩
  · simp [eql] at term

omit [DecidableEq I] in
theorem size_mono (c : WitnessPins.Coeff J) (p : I ↪ J) (P : Finset J) :
    (supportOf (sliced c p P)).card ≤ (supportOf c).card := by
  let f := (Finset.mapEmbedding p).toEmbedding
  have inc : (supportOf (sliced c p P)).map f ⊆ (supportOf c).image (fun M => M∩Finset.univ.map p) := by
    intro u mem
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp mem
    exact Finset.mem_image.mpr (original_term c p P hs)
  simpa only [Finset.card_map] using (Finset.card_le_card inc).trans Finset.card_image_le

variable [Fintype Y] [DecidableEq Y]

abbrev retain (p : I ↪ J) : I ⊕ Y ↪ J ⊕ Y := p.sumMap (Function.Embedding.refl Y)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y] in
theorem retain_disjSum (p : I ↪ J) (z : Finset I) (y : Finset Y) :
    (z.disjSum y).map (retain p) = (z.map p).disjSum y := by
  ext (x | x)
  · simp only [Finset.mem_map,Finset.inl_mem_disjSum]
    constructor
    · rintro ⟨(i|j),mem,eq⟩
      · exact ⟨i,Finset.inl_mem_disjSum.mp mem,Sum.inl.inj eq⟩
      · exact (Sum.inr_ne_inl eq).elim
    · rintro ⟨i,mem,rfl⟩; exact ⟨.inl i,Finset.inl_mem_disjSum.mpr mem,rfl⟩
  · simp only [Finset.mem_map,Finset.inr_mem_disjSum]
    constructor
    · rintro ⟨(i|j),mem,eq⟩
      · exact (Sum.inl_ne_inr eq).elim
      · exact Sum.inr.inj eq ▸ Finset.inr_mem_disjSum.mp mem
    · exact fun h => ⟨.inr x,Finset.inr_mem_disjSum.mpr h,rfl⟩

theorem retained_eval (p : Fin w ↪ Fin N) (origin : Finset (Fin N))
    (c : WitnessPins.Coeff (Fin N ⊕ Y)) (z : Finset (Fin w)) (y : Finset Y) :
    anf (sliced c (retain p) (origin.map .inl)) (z.disjSum y) = anf c ((WitnessPivots.pinned p origin z).disjSum y) := by
  rw [sliced_eval,retain_disjSum]
  have univ : (Finset.univ : Finset (Fin w ⊕ Y)) =
      (Finset.univ : Finset (Fin w)).disjSum Finset.univ := by ext (i | i) <;> simp
  rw [univ,retain_disjSum]
  congr 1
  ext (i | i) <;> simp [WitnessPivots.pinned,freeSet]

omit [DecidableEq I] in
theorem original_degree (c : WitnessPins.Coeff (J ⊕ Y)) (p : I ↪ J) (P : Finset (J ⊕ Y))
    {s : Finset (I⊕Y)} (hit : s∈supportOf (sliced c (retain p) P)) :
    ∃ M ∈ supportOf c, s.toLeft.card≤M.toLeft.card := by
  obtain ⟨M,hm,eq⟩ := original_term c (retain p) P hit
  refine ⟨M,hm,?_⟩
  have inc : s.toLeft.map p ⊆ M.toLeft := by
    intro j h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    apply Finset.mem_toLeft.mpr
    apply Finset.inter_subset_left (s₂ := Finset.univ.map (retain p))
    rw [eq]
    exact Finset.mem_map.mpr ⟨.inl i,Finset.mem_toLeft.mp hi,rfl⟩
  simpa only [Finset.card_map] using Finset.card_le_card inc

end Paper7.NormalBarrier.WitnessRestriction

#print axioms Paper7.NormalBarrier.WitnessRestriction.retained_eval
#print axioms Paper7.NormalBarrier.WitnessRestriction.original_degree
