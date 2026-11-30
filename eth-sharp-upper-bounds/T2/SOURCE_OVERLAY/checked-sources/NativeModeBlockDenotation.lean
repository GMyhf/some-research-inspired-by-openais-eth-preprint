import NativeModeLocalSemantics

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Menu (Slot Wires sAt)
open NativeBlockGroup (code good tail)

def Mode.decoded (m : Mode) (x : Wires m.a m.d → Bool) (q : Slot m.a) :
    Option (ChoiceWord (sAt m.a m.d q).b.Ngh (m.d q)) :=
  ChoiceWord.decodePorts _ _ (m.decoder q x).port.out

def Mode.answer (m : Mode) (x : Wires m.a m.d→Bool) (q : Slot m.a) :=
  (m.decoder q x).block.answer

theorem block_code_actual (m : Mode) (x : Wires m.a m.d→Bool) (side : Bool)
    (g : Fin m.a.J) (i : Fin (m.more side g+1)) :
    code (m.group side g x) i=m.answer x (m.slot side g i) := rfl

theorem tag_of_answer (m : Mode) (x : Wires m.a m.d→Bool) (q : Slot m.a) :
    (m.answer x q).headD false=false ↔ m.decoded x q=none := by
  unfold Mode.answer NativeBlockDecode.Job.answer
  have payload : ChoiceWord.decodePorts (m.decoder q x).block.N (m.decoder q x).block.d
      (m.decoder q x).block.raw=m.decoded x q := rfl
  rw [payload]
  cases m.decoded x q <;> simp

theorem successful_answer (m : Mode) (x : Wires m.a m.d→Bool) (q : Slot m.a)
    (w : ChoiceWord (sAt m.a m.d q).b.Ngh (m.d q))
    (h : m.decoded x q=some w) :
    m.answer x q=true::w.bits := by
  unfold Mode.answer NativeBlockDecode.Job.answer
  have payload : ChoiceWord.decodePorts (m.decoder q x).block.N (m.decoder q x).block.d
      (m.decoder q x).block.raw=m.decoded x q := rfl
  rw [payload,h]

theorem block_bad_iff (m : Mode) (x : Wires m.a m.d → Bool) (side : Bool)
    (g : Fin m.a.J) (i : Fin (m.more side g+1)) :
    good (m.group side g x) i=false ↔
      ((sAt m.a m.d (m.slot side g i)).b.Ngh.choose (m.d (m.slot side g i))) ≤
        lowNum (m.decoder (m.slot side g i) x).port.out := by
  let q := m.slot side g i
  have W : (m.decoder q x).port.out.length=Nat.clog 2 ((sAt m.a m.d q).b.Ngh.choose (m.d q)) :=
    (m.decoder q x).width
  unfold good
  rw [block_code_actual,tag_of_answer]
  change ChoiceWord.decodePorts _ _ _=none ↔ _
  rw [ChoiceWord.rejected_ports_iff]
  change (m.decoder q x).port.out.length≠Nat.clog 2 ((sAt m.a m.d q).b.Ngh.choose (m.d q)) ∨ _ ↔ _
  rw [W]
  simp

theorem block_exact_support (m : Mode) (x : Wires m.a m.d → Bool) (side : Bool)
    (g : Fin m.a.J) (i : Fin (m.more side g+1))
    (w : ChoiceWord (sAt m.a m.d (m.slot side g i)).b.Ngh (m.d (m.slot side g i)))
    (h : m.decoded x (m.slot side g i)=some w) :
    good (m.group side g x) i=true ∧
      tail (m.group side g x) i=w.bits ∧ w.bits.count true=m.d (m.slot side g i) := by
  unfold good tail
  rw [block_code_actual,successful_answer _ _ _ w h]
  refine ⟨rfl,?_,w.bits_count_true⟩
  change w.bits.take (sAt m.a m.d (m.slot side g i)).b.Ngh = w.bits
  exact List.take_of_length_le (by rw [ChoiceWord.bits_length])
#print axioms block_code_actual
#print axioms block_bad_iff
#print axioms block_exact_support
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata





