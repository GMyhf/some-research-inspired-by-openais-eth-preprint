import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryView
import Paper7.NativeBooleanLiterals

/-! Initialize a full native word from one actual original Boolean bit.
Every high bit is written as zero. The source input is retained. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision

def bitRows (w source dest : ℕ) : List Row:=
  zeroRows w dest++if w=0 then [] else [gate source source dest (fun x _=>x)]

theorem bit_old (w source dest : ℕ) (m : ℤ→Bool) (j : ℕ) (hj : j<dest) :
    rows 0 m (bitRows w source dest) j=m j := by
  rw [bitRows,rows_append]
  split
  · exact map_old w _ _ dest _ m j hj
  · simp only [rows,gate_value]
    rw [if_neg (by omega)]
    exact map_old w _ _ dest _ m j hj

theorem bit_outside (w source dest : ℕ) (m : ℤ→Bool) (j : ℕ) (hj : j<dest ∨ dest+w≤j) :
    rows 0 m (bitRows w source dest) j=m j := by
  rw [bitRows,rows_append]
  split
  · exact map_outside w _ _ dest _ m j hj
  next nz=>
    simp only [rows,gate_value]
    rw [if_neg (by omega)]
    exact map_outside w _ _ dest _ m j hj

theorem bit_value (w source dest : ℕ) (m : ℤ→Bool) (source_fit : source<dest) :
    view (rows 0 m (bitRows w source dest)) dest w=BitStream.low w (BitStream.digit (m source)) [] := by
  cases w with
  | zero=>rfl
  | succ w=>
    let z:=rows 0 m (zeroRows (w+1) dest)
    have old : z source=m source:=map_old (w+1) _ _ dest _ m source source_fit
    have zeros:=zero_value (w+1) dest m
    change z dest::view z (dest+1) w=false::BitStream.low w 0 [] at zeros
    have tail_:=List.cons.inj zeros |>.2
    rw [bitRows,if_neg (by omega),rows_append]
    change view (writeRow 0 z (gate source source dest (fun x _=>x))) dest (w+1)=_
    rw [view,gate_value,if_pos rfl,old,BitStream.low]
    have rest : view (writeRow 0 z (gate source source dest (fun x _=>x))) (dest+1) w=view z (dest+1) w:=by
      apply view_congr
      intro i hi
      rw [gate_value,if_neg (by omega)]
    rw [rest,tail_]
    cases h : m source <;> rfl

theorem bit_word (w source dest : ℕ) (m : ℤ→Bool) (source_fit : source<dest) :
    view (rows 0 m (bitRows w source dest)) dest w=encode w (NativeBoolean.bit (m source)) := by
  rw [bit_value w source dest m source_fit]
  cases h : m source
  · simpa [NativeBoolean.bit,BitStream.digit] using (encode_cast w 0).symm
  · simpa [NativeBoolean.bit,BitStream.digit] using (encode_cast w 1).symm

def bitTemplate (w source dest : Term k) : Family k:=
  .branch w (.constant 0) (zeroTemplate w dest)
    (.seq (zeroTemplate w dest) (gateTemplate source source dest (fun x _=>x)))

theorem bit_template (w source dest : Term k) (v : Fin k→ℕ) :
    (bitTemplate w source dest).rows v=bitRows (w.eval v) (source.eval v) (dest.eval v) := by
  simp only [bitTemplate,Family.rows,Term.eval,zero_template,gateTemplate,bitRows]
  split <;> simp_all [gate]

#print axioms bit_word
end Paper7.NativeBinary
