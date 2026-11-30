import NativeModeGenuinePayload
import NativeModeFoundation
import Mathlib.Data.List.OfFn

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Menu (Slot sAt)

private theorem zip_aligned {ι A B : Type} (l : List ι)
    (xs : ι→List A) (ys : ι→List B) (fit : ∀ i,(xs i).length=(ys i).length) :
    (l.flatMap xs).zip (l.flatMap ys)=l.flatMap (fun i=>(xs i).zip (ys i)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons,List.zip_append (fit x),ih]

def Mode.originalList (m : Mode) (q : Slot m.a) : List (Nat × Fin m.a.q.n) :=
  (sAt m.a m.d q).b.ordered

theorem slots_list (m : Mode) (side : Bool) (g : Fin m.a.J) :
    (List.finRange (m.more side g+1)).map (m.slot side g)=m.groupList side g := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,m.more_fit]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_finRange,Mode.slot,List.get_eq_getElem,
      Fin.coe_cast]

theorem source_left_concat (m : Mode) (g : Fin m.a.J) :
    (List.finRange (m.more false g+1)).flatMap
      (fun i=>m.originalList (m.slot false g i)) =
    NativeDescriptorMonomials.groupOrdered (leftSourceBucket ⟨m,g⟩) := by
  unfold NativeDescriptorMonomials.groupOrdered
  rw [←List.flatMap_map,slots_list]
  unfold Mode.groupList
  simp only [group_indices_order,List.flatMap_map]
  all_goals rfl

theorem source_right_concat (m : Mode) (g : Fin m.a.J) :
    (List.finRange (m.more true g+1)).flatMap
      (fun i=>m.originalList (m.slot true g i)) =
    NativeDescriptorMonomials.rightGroupOrdered (rightSourceBucket ⟨m,g⟩) := by
  unfold NativeDescriptorMonomials.rightGroupOrdered
  rw [←List.flatMap_map,slots_list]
  unfold Mode.groupList
  simp only [group_indices_order,List.flatMap_map]
  all_goals rfl

/-- The shared physical decoder's local decoded mask and that side's
literal source incidence list are paired at the same positions. Both
sides are formed from the same global ChoiceWord, never independent
rank enumerations. -/
theorem native_origin_zip (m : Mode) (w : Choices m) (side : Bool) (g : Fin m.a.J) :
    let li := List.finRange (m.more side g+1)
    (li.flatMap (fun i=>m.originalList (m.slot side g i))).zip
      (m.group side g (encodedRoot m w)).result.tail =
      li.flatMap (fun i=>(m.originalList (m.slot side g i)).zip (w (m.slot side g i)).bits) := by
  dsimp only
  rw [genuine_group_support]
  simp only [List.tail_cons]
  apply zip_aligned
  intro i
  rw [Mode.originalList,NativeBucket.ordered_count,ChoiceWord.bits_length]

#print axioms slots_list
#print axioms source_left_concat
#print axioms source_right_concat
#print axioms native_origin_zip
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
