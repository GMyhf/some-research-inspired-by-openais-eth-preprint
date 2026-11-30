import NativeModePickedSupport
import NativeModeLoadedRootZip

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open NativeBucket.Width.Menu (Slot sAt)
open NativeBucket.Width.NativeModeMetadata

private theorem select_zip {α : Type} {n : Nat} (xs : List α) (bits : List Bool)
    (hx : xs.length=n) (hb : bits.length=n) (e : α) :
    (e,true) ∈ xs.zip bits ↔
    ∃ i : Fin n, xs.get (Fin.cast hx.symm i)=e ∧ bits.get (Fin.cast hb.symm i)=true := by
  let l := xs.zip bits
  have hl : l.length = n := by simp only [l, List.length_zip, hx, hb, Nat.min_self]
  have hg (i : Fin l.length) :
      l.get i = (xs.get (Fin.cast hx.symm (Fin.cast hl i)),bits.get (Fin.cast hb.symm (Fin.cast hl i))) := by
    simp only [l, List.get_eq_getElem, List.getElem_zip, Fin.coe_cast]
  change (e,true) ∈ l ↔ _
  rw [List.mem_iff_get]
  constructor
  · rintro ⟨i, hi⟩
    rw [hg i] at hi
    exact ⟨Fin.cast hl i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  · rintro ⟨i, he, hb'⟩
    let j := Fin.cast hl.symm i
    refine ⟨j, ?_⟩
    have hj : Fin.cast hl j = i := Fin.ext rfl
    rw [hg j, hj, he, hb']
/-- Reading a zipped block accesses the same slot in the original
occurrence list and the decoded choice word. -/
private theorem selected_block_zip (m : Mode) (w : Choices m) (q : Slot m.a)
    (e : Nat × Fin m.a.q.n) :
    (e,true) ∈ (m.originalList q).zip (w q).bits ↔
      ∃ i : Fin (sAt m.a m.d q).b.Ngh,
        rawAt m ⟨q,i⟩=e ∧ loadedBit m w ⟨q,i⟩=true := by
  exact select_zip (m.originalList q) (w q).bits
    (NativeBucket.ordered_count _) (ChoiceWord.bits_length (w q)) e

theorem actual_left_selected_occurrence (a : Environment) (w : Choices a.m)
    (g : Fin a.m.a.J) (e : Nat × Fin a.m.a.q.n) :
    (e,true) ∈ (NativeDescriptorMonomials.groupOrdered (leftSourceBucket ⟨a.m,g⟩)).zip
      (a.leftJob g (encodedRoot a.m w)).mask ↔
    ∃ j : Fin (a.m.more false g+1),
      ∃ i : Fin (sAt a.m.a a.m.d (a.m.slot false g j)).b.Ngh,
        rawAt a.m ⟨a.m.slot false g j,i⟩=e ∧
        loadedBit a.m w ⟨a.m.slot false g j,i⟩=true := by
  rw [loaded_left_support_zip, List.mem_flatMap]
  simp only [List.mem_finRange, true_and, selected_block_zip]

theorem actual_right_selected_occurrence (a : Environment) (w : Choices a.m)
    (g : Fin a.m.a.J) (e : Nat × Fin a.m.a.q.n) :
    (e,true) ∈ (NativeDescriptorMonomials.rightGroupOrdered (rightSourceBucket ⟨a.m,g⟩)).zip
      (a.rightJob g (encodedRoot a.m w)).mask ↔
    ∃ j : Fin (a.m.more true g+1),
      ∃ i : Fin (sAt a.m.a a.m.d (a.m.slot true g j)).b.Ngh,
        rawAt a.m ⟨a.m.slot true g j,i⟩=e ∧
        loadedBit a.m w ⟨a.m.slot true g j,i⟩=true := by
  rw [loaded_right_support_zip, List.mem_flatMap]
  simp only [List.mem_finRange, true_and, selected_block_zip]

#print axioms actual_left_selected_occurrence
#print axioms actual_right_selected_occurrence
end SharpETH.Compact.NativeSourceCount

