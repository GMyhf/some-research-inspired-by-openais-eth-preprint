import NativeModeBlockDenotation

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Menu (Slot Wires wirePairs left right)

abbrev Fibre (m : Mode) (q : Slot m.a) :=
  {e : Wires m.a m.d // (wirePairs m.a m.d).get e=q}

def fibreMasks (m : Mode) :
    (Wires m.a m.d → Bool) ≃ (∀ q : Slot m.a, Fibre m q → Bool) where
  toFun x _ i := x i.val
  invFun y i := y ((wirePairs m.a m.d).get i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext q e
    cases e with
    | mk e h =>
      subst q
      rfl

theorem pair_member_fibre (m : Mode) (q : Slot m.a) (e : Wires m.a m.d) :
    e∈pairIds (left m.a m.d) (right m.a m.d) q.1 q.2 ↔
      (wirePairs m.a m.d).get e=q := by
  unfold pairIds
  rw [List.mem_filter]
  have h := List.mem_finRange e
  have q' : (decide (left m.a m.d e=q.1) && decide (right m.a m.d e=q.2))=true ↔
      (wirePairs m.a m.d).get e=q := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact Prod.ext_iff.symm
  exact (and_iff_right h).trans q'
def pair_get_fibre (m : Mode) (q : Slot m.a)
    (i : Fin (pairIds (left m.a m.d) (right m.a m.d) q.1 q.2).length) :
    Fibre m q :=
  ⟨(pairIds (left m.a m.d) (right m.a m.d) q.1 q.2).get i,
    (pair_member_fibre m q _).mp (List.get_mem ..)⟩

/-- True rank addresses are exactly the physical common ordered fibre.
This equivalence can be used to reindex the global Boolean cube. -/
def pair_index_equiv (m : Mode) (q : Slot m.a) :
    Fin (pairIds (left m.a m.d) (right m.a m.d) q.1 q.2).length ≃ Fibre m q :=
  Equiv.ofBijective (pair_get_fibre m q) (by
    let l := pairIds (left m.a m.d) (right m.a m.d) q.1 q.2
    have nd : l.Nodup := (List.nodup_finRange _).filter _
    constructor
    · intro i j h
      exact (List.nodup_iff_injective_get.mp nd) (congrArg Subtype.val h)
    · intro z
      have hz : z.val∈l := (pair_member_fibre m q _).mpr z.property
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
      exact ⟨i,Subtype.ext hi⟩)

def wordChoices (m : Mode) :=
  ∀ q : Slot m.a, Fin (pairIds (left m.a m.d) (right m.a m.d) q.1 q.2).length → Bool

def allBlockWords (m : Mode) : (Wires m.a m.d → Bool) ≃ wordChoices m :=
  (fibreMasks m).trans (Equiv.piCongrRight (fun q =>
    Equiv.arrowCongr (pair_index_equiv m q).symm (Equiv.refl Bool)))
theorem block_bytes (m : Mode) (x : Wires m.a m.d → Bool) (q : Slot m.a) :
    (m.decoder q x).port.out = List.ofFn (allBlockWords m x q) := by
  change (pairIds (left m.a m.d) (right m.a m.d) q.1 q.2).map x = _
  simp only [List.ofFn_eq_map]
  conv_lhs =>
    rw [← List.finRange_map_get (pairIds (left m.a m.d) (right m.a m.d) q.1 q.2),
      List.map_map]
  rfl

#print axioms fibreMasks
#print axioms allBlockWords
#print axioms block_bytes
#print axioms pair_member_fibre
#print axioms pair_index_equiv
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata



