import Paper7.MainSparseChoice

/-! Actual surviving insertions and deletion witnesses of both MAIN
sparsification children. All petals survive even when they overlap. -/

namespace Paper7.MainSparse
open scoped BigOperators

variable {V:Type} [DecidableEq V]

def additions (F:Form V) (p:Candidate V) (side:Bool) : Form V :=
  if side then petals F p.1 p.2 ∪ units p.2 else {p.2}
def raw (F:Form V) (p:Candidate V) (side:Bool) := remaining F p.1 p.2 ∪ additions F p side
def child (F:Form V) (p:Candidate V) (side:Bool) := minimal (raw F p side)
def inserted (F:Form V) (p:Candidate V) (side:Bool) := child F p side\F

theorem left_eq (F:Form V) (p:Candidate V) : child F p false=left F p.1 p.2 := by
  simp [child,raw,additions,left]
theorem right_eq (F:Form V) (p:Candidate V) : child F p true=right F p.1 p.2 := by
  simp [child,raw,additions,right,Finset.union_assoc]

theorem selected_witness {F:Form V} {M:ℕ} (m:0<M) {p:Candidate V} (h:violation F M p.1 p.2) :
    (selected F p.1 p.2).Nonempty := Finset.card_pos.mp ((pow_pos m _).trans_le h.2.2)

theorem core_strict {F:Form V} {M:ℕ} {p:Candidate V} (h:violation F M p.1 p.2)
    {C:Cl V} (mem:C∈selected F p.1 p.2) : p.2⊂C := by
  obtain ⟨_,size,sub⟩ := Finset.mem_filter.mp mem
  exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => by have le := h.2.1; rw [e,size] at le; exact (Nat.lt_irrefl _ le)⟩

theorem petal_size {F:Form V} {p:Candidate V} {C:Cl V} (mem:C∈selected F p.1 p.2) :
    (C\p.2).card=p.1-p.2.card := by
  obtain ⟨_,size,sub⟩ := Finset.mem_filter.mp mem
  rw [Finset.card_sdiff_of_subset sub,size]

theorem petal_strict {F:Form V} {M:ℕ} {p:Candidate V} (h:violation F M p.1 p.2)
    {C:Cl V} (mem:C∈selected F p.1 p.2) : C\p.2⊂C := by
  obtain ⟨l,lh⟩ := h.1
  have hc := (Finset.mem_filter.mp mem).2.2 lh
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun eq =>
    (Finset.mem_sdiff.mp (show l∈C\p.2 by rwa [eq])).2 lh⟩

omit [DecidableEq V] in
theorem no_old_below {F:Form V} (anti:antichain F) {C E:Cl V} (inF:C∈F) (sub:E⊂C) :
    ∀D∈F, ¬D⊆E := by
  intro D hD smaller
  have eq := anti D hD C inF (smaller.trans sub.1)
  exact sub.2 (eq ▸ smaller)

theorem opposite_free {F:Form V} (clean:∀C∈F,¬taut C) {p:Candidate V} {C:Cl V}
    (mem:C∈selected F p.1 p.2) {l:Lit V} (hit:l∈p.2) : flip l∉C\p.2 :=
  fun opp => clean _ (Finset.mem_filter.mp mem).1 ⟨l,(Finset.mem_filter.mp mem).2.2 hit,(Finset.mem_sdiff.mp opp).1⟩

theorem raw_dominates {F:Form V} (p:Candidate V) (side:Bool) {C:Cl V} (old:C∈F) :
    ∃E∈raw F p side,E⊆C := by
  by_cases h:C∈selected F p.1 p.2
  · cases side with
    | false =>
      exact ⟨p.2,Finset.mem_union_right _ (by simp [additions]),(Finset.mem_filter.mp h).2.2⟩
    | true =>
      exact ⟨C\p.2,Finset.mem_union_right _ (by apply Finset.mem_union_left; exact Finset.mem_image.mpr ⟨C,h,rfl⟩),Finset.sdiff_subset⟩
  · exact ⟨C,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨old,h⟩),Finset.Subset.rfl⟩

theorem deletion_witness {F:Form V} (anti:antichain F) (p:Candidate V) (side:Bool) {C:Cl V}
    (old:C∈F) (gone:C∉child F p side) : ∃E∈inserted F p side,E⊂C := by
  obtain ⟨D,hD,sub⟩ := raw_dominates p side old
  obtain ⟨E,hE,sm⟩ := minimal_below (raw F p side) D hD
  have live : E∈child F p side := hE
  have small := sm.trans sub
  have ne : E≠C := fun eq => gone (eq ▸ live)
  exact ⟨E,Finset.mem_sdiff.mpr ⟨live,fun h => ne (anti E h C old small)⟩,Finset.ssubset_iff_subset_ne.mpr ⟨small,ne⟩⟩

theorem inserted_mem_additions {F:Form V} (p:Candidate V) (side:Bool) {E:Cl V}
    (mem:E∈inserted F p side) : E∈additions F p side := by
  obtain ⟨live,new⟩ := Finset.mem_sdiff.mp mem
  exact (Finset.mem_union.mp (Finset.mem_filter.mp live).1).resolve_left (fun h => new (Finset.mem_sdiff.mp h).1)

theorem left_insertion {F:Form V} (anti:antichain F) {M:ℕ} (m:0<M) {p:Candidate V}
    (h:violation F M p.1 p.2) : p.2∈inserted F p false := by
  obtain ⟨C,mem⟩ := selected_witness m h
  have no := no_old_below anti (Finset.mem_filter.mp mem).1 (core_strict h mem)
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp [additions]),?_⟩,fun old => no _ old Finset.Subset.rfl⟩
  intro D hD sub
  rcases Finset.mem_union.mp hD with old|same
  · exact False.elim (no D (Finset.mem_sdiff.mp old).1 sub)
  · rw [show D=p.2 from by simpa [additions] using same]

theorem right_petal {F:Form V} (anti:antichain F) (clean:∀C∈F,¬taut C) {M:ℕ} {p:Candidate V}
    (h:violation F M p.1 p.2) {C:Cl V} (mem:C∈selected F p.1 p.2) :
    C\p.2∈inserted F p true := by
  let P := C\p.2
  have no := no_old_below anti (Finset.mem_filter.mp mem).1 (petal_strict h mem)
  have fresh : P∈petals F p.1 p.2 := Finset.mem_image.mpr ⟨C,mem,rfl⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ fresh),?_⟩,fun old => no _ old Finset.Subset.rfl⟩
  intro D hD sub
  rcases Finset.mem_union.mp hD with old|new
  · exact False.elim (no D (Finset.mem_sdiff.mp old).1 sub)
  · change D∈petals F p.1 p.2 ∪ units p.2 at new
    rcases Finset.mem_union.mp new with petal|unit
    · obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp petal
      have size : (Y\p.2).card=P.card := (petal_size hy).trans (petal_size mem).symm
      exact (Finset.eq_of_subset_of_card_le sub size.ge).ge
    · obtain ⟨l,lh,rfl⟩ := Finset.mem_image.mp unit
      exact False.elim (opposite_free clean mem lh (sub (Finset.mem_singleton_self _)))

theorem insertion_width {F:Form V} {M:ℕ} {p:Candidate V} (h:violation F M p.1 p.2) (side:Bool) {E:Cl V}
    (mem:E∈inserted F p side) : 0<E.card ∧ E.card<p.1 := by
  have add := inserted_mem_additions p side mem
  have hc := Finset.card_pos.mpr h.1
  have ord := h.2.1
  cases side with
  | false =>
    have e : E=p.2 := by simpa [additions] using add
    exact e ▸ ⟨hc,ord⟩
  | true =>
    rcases Finset.mem_union.mp add with pe|un
    · obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp pe
      rw [petal_size hC]
      omega
    · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp un
      simp only [Finset.card_singleton]
      omega

theorem petal_count (F:Form V) (p:Candidate V) : (petals F p.1 p.2).card=degree F p.1 p.2 := by
  apply Finset.card_image_of_injOn
  intro C hC D hD equal
  have a := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hC).2.2
  have b := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hD).2.2
  rw [←a,←b]
  exact congrArg (fun P => P∪p.2) equal

theorem right_insertions {F:Form V} (anti:antichain F) (clean:∀C∈F,¬taut C) {M:ℕ} {p:Candidate V}
    (h:violation F M p.1 p.2) :
    M^(p.1-p.2.card)≤((inserted F p true).filter (fun C => C.card=p.1-p.2.card)).card := by
  apply h.2.2.trans
  rw [←petal_count F p]
  apply Finset.card_le_card
  intro e he
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨right_petal anti clean h hC,petal_size hC⟩

end Paper7.MainSparse

#print axioms Paper7.MainSparse.deletion_witness
#print axioms Paper7.MainSparse.right_insertions
