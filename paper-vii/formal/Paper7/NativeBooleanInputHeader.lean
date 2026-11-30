import Paper7.NativeBooleanBinaryCode

/-! The first divider in the actual original symbol file determines
its declared input count. These facts read the original serialized data. -/
namespace Paper7.NativeBoolean.BinaryCode
open WordSimulation.MultiTape

theorem input_small (D : Description) : D.inputs<D.write.length:=by
  simp only [Description.write,numeral,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem input_tick (D : Description) (i : ℕ) (hi : i<D.inputs) :
    Streaming.sym .blank D.write i=.tick:=by
  have first : i<(numeral D.inputs).length:=by simp only [numeral,List.length_append,List.length_replicate,List.length_cons,List.length_nil];omega
  have left : i<(numeral D.inputs++numeral D.precision).length:=by rw [List.length_append];omega
  rw [Streaming.sym,if_neg (Int.natCast_nonneg i).not_gt]
  change ((numeral D.inputs++numeral D.precision)++file D.body)[i]?.getD Symbol.blank=Symbol.tick
  rw [List.getElem?_append_left left,List.getElem?_append_left first]
  simp [numeral,List.getElem?_append_left (show i<(List.replicate D.inputs Symbol.tick).length by simpa using hi),hi]

theorem input_divider (D : Description) : Streaming.sym .blank D.write D.inputs=.divider:=by
  have first : D.inputs<(numeral D.inputs).length:=by simp only [numeral,List.length_append,List.length_replicate,List.length_cons,List.length_nil];omega
  have left : D.inputs<(numeral D.inputs++numeral D.precision).length:=by rw [List.length_append];omega
  rw [Streaming.sym,if_neg (Int.natCast_nonneg D.inputs).not_gt]
  change ((numeral D.inputs++numeral D.precision)++file D.body)[D.inputs]?.getD Symbol.blank=Symbol.divider
  rw [List.getElem?_append_left left,List.getElem?_append_left first]
  simp [numeral]

theorem first_divider (D : Description) (i : ℕ) (hi : i<D.inputs) :
    digits (Streaming.sym .blank D.write i) 1=false:=by rw [input_tick D i hi];rfl

theorem at_divider (D : Description) : digits (Streaming.sym .blank D.write D.inputs) 1=true:=by
  rw [input_divider];rfl

#print axioms input_tick
#print axioms input_divider
end Paper7.NativeBoolean.BinaryCode
