import Paper7.NativeArithmeticFile
import Paper7.NativeBinaryView

/-! Every interpreted opcode, predecessor and literal is read at its
actual offset in the original finite bit file. -/
namespace Paper7.NativeArithmeticFile
open NativeBinary

theorem record_fields (count pos : ℕ) (p : Instruction w) (m : ℤ→Bool)
    (loaded : view m pos (p.bits count).length=p.bits count) :
    (∀i,i<4 → m (pos+i:ℕ)=decide (i=p.kind.val)) ∧
    (∀i,i<count → m (pos+4+i:ℕ)=decide (i=p.first)) ∧
    (∀i,i<count → m (pos+4+count+i:ℕ)=decide (i=p.second)) ∧
    view m (pos+4+2*count) w=encode w p.literal := by
  let tags:=List.ofFn (fun i : Fin 4=>decide (i.val=p.kind.val))
  let first:=List.ofFn (fun i : Fin count=>decide (i.val=p.first))
  let second:=List.ofFn (fun i : Fin count=>decide (i.val=p.second))
  let literal:=encode w p.literal
  obtain ⟨tag,tail1⟩:=view_split m pos tags (first++second++literal)
    (by simpa only [Instruction.bits,tags,first,second,literal,List.append_assoc] using loaded)
  simp only [tags,List.length_ofFn] at tag tail1
  obtain ⟨left,tail2⟩:=view_split m (pos+4) first (second++literal) (by simpa only [List.append_assoc] using tail1)
  simp only [first,List.length_ofFn] at left tail2
  obtain ⟨right,last⟩:=view_split m (pos+4+count) second literal tail2
  simp only [second,List.length_ofFn] at right last
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    exact view_field m pos 4 _ tag ⟨i,hi⟩
  · intro i hi
    exact view_field m (pos+4) count _ left ⟨i,hi⟩
  · intro i hi
    exact view_field m (pos+4+count) count _ right ⟨i,hi⟩
  · simpa only [literal,encode_length,show pos+4+count+count=pos+4+2*count by omega] using last

theorem file_head (count pos : ℕ) (p : Instruction w) (ps : List (Instruction w)) (m : ℤ→Bool)
    (loaded : view m pos (file count (p::ps)).length=file count (p::ps)) :
    view m pos (p.bits count).length=p.bits count ∧
    view m (pos+span w count) (file count ps).length=file count ps := by
  have h:=view_split m pos (p.bits count) (file count ps) loaded
  simpa only [record_length] using h

#print axioms record_fields
end Paper7.NativeArithmeticFile
