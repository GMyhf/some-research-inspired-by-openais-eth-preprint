import NativeLiveRow

namespace SharpETH.Compact.LiveDomain
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeHighTerm (mask Term exact_term)

def high (a : NativeHighRow.Job) := a.T ∪ a.F
def normalized (a : NativeHighRow.Job) :=
  NativeSupportParity.stable (NativeHighNormalized.prepared a).ts []
    (NativeHighNormalized.prepared a).ts
def liveRow (a : NativeHighRow.Job) : Row := ⟨a.n,high a,normalized a⟩

private theorem fill (a : NativeHighRow.Job) (b : Bool) :
    (mask a.T).flatMap (fun _=>[b]) = List.replicate a.n b := by
  rw [←List.map_eq_flatMap]
  simp [mask,List.ofFn_eq_map,Function.comp_def]

private theorem extracted (a : NativeHighRow.Job) :
    mask ((Finset.univ\a.T)\a.F) = List.ofFn (free (high a)) := by
  unfold mask
  apply congrArg List.ofFn
  funext i
  by_cases ht:i∈a.T <;> by_cases hf:i∈a.F <;>
    simp [Finset.mem_sdiff,high,free,ht,hf]

theorem actual_selector : Computes NativeHighRow.Job.src (fun a=>List.ofFn (free (high a))) := by
  let src := NativeHighRow.Job.src
  let p := copy src
  let T := p.first
  let F := p.second.first
  have z : Prints src (fun a=>mask (∅ : Finset (Fin a.n))) := by
    apply (T.then_ (substitute (fun a : NativeHighRow.Job=>mask a.T) (fun _=>[false]))).congr
    intro a
    rw [fill]
    simp [mask,List.ofFn_eq_map]
  have one : Prints src (fun a=>mask (Finset.univ : Finset (Fin a.n))) := by
    apply (T.then_ (substitute (fun a : NativeHighRow.Job=>mask a.T) (fun _=>[true]))).congr
    intro a
    rw [fill]
    simp [mask,List.ofFn_eq_map]
  let q₁ := fun a : NativeHighRow.Job=>Term.mk a.n a.T ∅ Finset.univ
  let q₂ := fun a : NativeHighRow.Job=>Term.mk a.n a.F ∅ (Finset.univ\a.T)
  have run₁ := (T.both (z.both one)).computes.then_ (exact_term.reindex q₁)
  have left : Computes src (fun a=>mask (Finset.univ\a.T)) :=
    run₁.then_ (dropOne (fun a : NativeHighRow.Job=>decide (¬Disjoint (Finset.univ : Finset (Fin a.n)) ∅))
      (fun a=>mask (Finset.univ\a.T))).computes
  have run₂ := (F.computes.both (z.computes.both left)).then_ (exact_term.reindex q₂)
  apply (run₂.then_ (dropOne (fun a : NativeHighRow.Job=>decide (¬Disjoint (Finset.univ\a.T) ∅))
    (fun a=>mask ((Finset.univ\a.T)\a.F))).computes).congr
  exact extracted

theorem live_support (a : NativeHighRow.Job) (S : Finset (Fin a.n))
    (h : S∈normalized a) : Disjoint S (high a) := by
  have hi := (NativeSupportParity.mem_stable ..).mp h
  exact (HighSubstitute.surviving_support hi.1).choose_spec.2.2

theorem computes_live_row : Computes NativeHighRow.Job.src (fun a=>(liveRow a).out) :=
  (actual_selector.both NativeHighNormalized.computes_restrict_normalize).then_
    (computes_project.reindex liveRow)

theorem live_parity (a : NativeHighRow.Job) (A : Finset (Free (high a)))
    (good : Disjoint a.T a.F) :
    HighSubstitute.residue ((normalized a).map (project (high a))) A =
      HighSubstitute.residue a.ts ((A.map (embed (high a)))∪a.T) := by
  have dis : Disjoint (A.map (embed (high a))) a.F := by
    apply Finset.disjoint_left.mpr
    intro i hit bad
    exact Finset.disjoint_left.mp (map_disjoint (high a) A) hit (Finset.mem_union_right _ bad)
  rw [HighSubstitute.residue_eq, count_project _ _ _ (live_support a), ←HighSubstitute.residue_eq]
  exact NativeHighNormalized.original_parity a _ good dis

private def tick_ (b : Bool) : List Bool := if b then [true] else []

private theorem count_word (w : List Bool) :
    w.flatMap tick_ = tally (w.filter id).length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [tick_,tally,ih,List.replicate_succ]

def packed (a : NativeHighRow.Job) :=
  pair (tally (Paper7.NativePhysicalSlots.slots (free (high a))).length) (liveRow a).out

/-- Include the true measured domain size, even when no terms survive.
Downstream branching must never use original padded width again. -/
theorem computes_live_packet : Computes NativeHighRow.Job.src packed := by
  have size : Computes NativeHighRow.Job.src
      (fun a=>tally (Paper7.NativePhysicalSlots.slots (free (high a))).length) := by
    apply (actual_selector.then_ (substitute (fun a : NativeHighRow.Job=>List.ofFn (free (high a))) tick_).computes).congr
    intro a
    rw [count_word]
    simp [List.ofFn_eq_map,Paper7.NativePhysicalSlots.slots,List.filter_map]
  exact size.both computes_live_row

def branchAssignments (a : NativeHighRow.Job) (good : Disjoint a.T a.F) :
    Finset (Free (high a)) ≃ {S : Finset (Fin a.n) // a.T⊆S ∧ Disjoint S a.F} where
  toFun X := ⟨X.map (embed (high a)) ∪ a.T,
    ⟨Finset.subset_union_right, by
      apply Finset.disjoint_left.mpr
      intro i hi fi
      rcases Finset.mem_union.mp hi with h|h
      · exact Finset.disjoint_left.mp (map_disjoint (high a) X) h (Finset.mem_union_right _ fi)
      · exact Finset.disjoint_left.mp good h fi⟩⟩
  invFun S := project (high a) S.val
  left_inv X := by
    ext i
    rw [mem_project,Finset.mem_union,mem_image]
    have no : embed (high a) i∉a.T := fun h=>embed_free (high a) i (Finset.mem_union_left _ h)
    simp [no]
  right_inv S := by
    apply Subtype.ext
    have dis : Disjoint (S.val\a.T) (high a) := by
      apply Finset.disjoint_left.mpr
      intro i hi h
      obtain ⟨hit,miss⟩ := Finset.mem_sdiff.mp hi
      rcases Finset.mem_union.mp h with t|f
      · exact miss t
      · exact Finset.disjoint_left.mp S.property.2 hit f
    have same : project (high a) S.val = project (high a) (S.val\a.T) := by
      ext i
      rw [mem_project,mem_project,Finset.mem_sdiff]
      have no : embed (high a) i∉a.T := fun h=>embed_free (high a) i (Finset.mem_union_left _ h)
      simp [no]
    change ((project (high a) S.val).map (embed (high a))) ∪ a.T = S.val
    rw [same,map_project _ _ dis]
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (⟨hit,_⟩|t)
      · exact hit
      · exact S.property.1 t
    · intro hi
      by_cases t:i∈a.T
      · exact Or.inr t
      · exact Or.inl ⟨hi,t⟩

theorem live_distinct (a : NativeHighRow.Job) :
    ((normalized a).map (project (high a))).Nodup := by
  apply List.Nodup.map_on _ (NativeSupportParity.stable_nodup ..)
  intro S hS R hR e
  have q := congrArg (fun s => s.map (embed (high a))) e
  dsimp only at q
  rwa [map_project _ _ (live_support a S hS),map_project _ _ (live_support a R hR)] at q

#print axioms live_distinct
#print axioms branchAssignments
#print axioms computes_live_packet
#print axioms actual_selector
#print axioms computes_live_row
#print axioms live_parity
end SharpETH.Compact.LiveDomain





