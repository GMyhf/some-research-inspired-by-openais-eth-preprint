import NativeModeSourceMembership
import NativeModeSelectedZip

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open NativeBucket.Width.Menu (Slot sAt leftOwner rightOwner)
open NativeBucket.Width.NativeModeMetadata

private theorem slot_for_end (m : Mode) (side : Bool) (q : Slot m.a) :
    ∃ i : Fin (m.more side (endpoint side q)+1), m.slot side (endpoint side q) i=q := by
  have member : q ∈ m.groupList side (endpoint side q) := by
    unfold Mode.groupList groupIndices
    exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,
      decide_eq_true rfl⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp member
  let i := Fin.cast (m.more_fit side (endpoint side q)).symm j
  refine ⟨i,?_⟩
  unfold Mode.slot
  rw [show Fin.cast (m.more_fit side (endpoint side q)) i=j from Fin.ext rfl]
  exact hj

private theorem selected_end_iff (m : Mode) (w : Choices m) (side : Bool) (g : Fin m.a.J)
    (e : Incidence m.a.q) :
    (∃ j : Fin (m.more side g+1), ∃ i : Fin (sAt m.a m.d (m.slot side g j)).b.Ngh,
      rawAt m ⟨m.slot side g j,i⟩=(e.val.1.val,e.val.2) ∧
      loadedBit m w ⟨m.slot side g j,i⟩=true) ↔
    e∈toSourceSupport m w ∧ endpoint side (leftOwner m.a e.val.1,rightOwner m.a e.val.2)=g := by
  constructor
  · rintro ⟨j,i,hraw,hbit⟩
    let c : BlockPos m := ⟨m.slot side g j,i⟩
    have hr := (occurrence_exact m c).trans hraw
    have hc : occurrence m c = e :=
      by
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext
          exact congrArg (fun p : Nat × Fin m.a.q.n => p.1) hr
        · exact congrArg (fun p : Nat × Fin m.a.q.n => p.2) hr
    refine ⟨(in_source_support_iff_raw m w e).mpr ⟨c,hraw,hbit⟩,?_⟩
    rw [← hc, occurrence_block m c]
    exact m.slot_home side g j
  · rintro ⟨hs,hg⟩
    obtain ⟨c,hraw,hbit⟩ := (in_source_support_iff_raw m w e).mp hs
    have hr := (occurrence_exact m c).trans hraw
    have hc : occurrence m c = e :=
      by
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext
          exact congrArg (fun p : Nat × Fin m.a.q.n => p.1) hr
        · exact congrArg (fun p : Nat × Fin m.a.q.n => p.2) hr
    rw [← hc, occurrence_block m c] at hg
    rcases c with ⟨q,i⟩
    dsimp only at hg
    cases hg
    obtain ⟨j,hj⟩ := slot_for_end m side q
    have hh : ∃ a : BlockPos m, a.1 = m.slot side (endpoint side q) j ∧
        rawAt m a=(e.val.1.val,e.val.2) ∧ loadedBit m w a=true :=
      ⟨⟨q,i⟩,hj.symm,hraw,hbit⟩
    rcases hh with ⟨⟨r,i'⟩,hm,hr,hb⟩
    dsimp only at hm
    subst r
    exact ⟨j,i',hr,hb⟩

theorem actual_left_source_membership (a : Environment) (w : Choices a.m)
    (g : Fin a.m.a.J) (e : Incidence a.m.a.q) :
    ((e.val.1.val,e.val.2),true) ∈
      (NativeDescriptorMonomials.groupOrdered (leftSourceBucket ⟨a.m,g⟩)).zip
        (a.leftJob g (encodedRoot a.m w)).mask ↔
      e∈toSourceSupport a.m w ∧ leftOwner a.m.a e.val.1=g := by
  rw [actual_left_selected_occurrence]
  exact selected_end_iff a.m w false g e

theorem actual_right_source_membership (a : Environment) (w : Choices a.m)
    (g : Fin a.m.a.J) (e : Incidence a.m.a.q) :
    ((e.val.1.val,e.val.2),true) ∈
      (NativeDescriptorMonomials.rightGroupOrdered (rightSourceBucket ⟨a.m,g⟩)).zip
        (a.rightJob g (encodedRoot a.m w)).mask ↔
      e∈toSourceSupport a.m w ∧ rightOwner a.m.a e.val.2=g := by
  rw [actual_right_selected_occurrence]
  exact selected_end_iff a.m w true g e

#print axioms actual_left_source_membership
#print axioms actual_right_source_membership
end SharpETH.Compact.NativeSourceCount