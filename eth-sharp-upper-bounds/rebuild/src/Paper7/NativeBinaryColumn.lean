import Paper7.WordMultiTapeFlatAIG
import Paper7.WordMultiTapeTemplateRecords
import Paper7.FinitePrecisionAddressWriter

/-! Fixed physical Boolean records for a binary full-adder column.
The two actual input cells and the destination may alias. Four public
scratch positions store the carry and intermediate bits. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat

def gate (a b d : ℕ) (f : Bool→Bool→Bool) : Row:=⟨a,b,d,mask f⟩

theorem gate_value (a b d : ℕ) (j : ℤ) (f : Bool→Bool→Bool) (m : ℤ→Bool) :
    writeRow 0 m (gate a b d f) j=if j=(d:ℤ) then f (m a) (m b) else m j := by
  simp [writeRow,gate,mask_value,Function.update_apply]

def columnRows (a b d s : ℕ) : List Row:=
  [gate a b (s+1) xor,
   gate a b (s+2) (· && ·),
   gate (s+1) s d xor,
   gate (s+1) s (s+3) (· && ·),
   gate (s+2) (s+3) s (· || ·)]

theorem column_value (a b d s : ℕ) (m : ℤ→Bool)
    (ha : a<s) (hb : b<s) (hd : d<s) :
    let v:=rows 0 m (columnRows a b d s)
    v d=(BitStream.column (m a) (m b) (m s)).1 ∧
    v s=(BitStream.column (m a) (m b) (m s)).2 ∧
    ∀j : ℕ,j<s → j≠d → v j=m j := by
  dsimp only
  constructor
  · simp (disch := omega) [columnRows,rows,gate_value,BitStream.column,if_neg]
  constructor
  · simp (disch := omega) [columnRows,rows,gate_value,BitStream.column,if_neg]
  · intro j hj hne
    simp (disch := omega) [columnRows,rows,gate_value,if_neg]

theorem column_length (a b d s : ℕ) : (columnRows a b d s).length=5:=rfl

theorem column_inside (a b d s : ℕ) (ha : a<s) (hb : b<s) (hd : d<s) :
    Inside (s+4) (columnRows a b d s) := by
  intro r hr
  simp only [columnRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> dsimp [gate] <;> omega

#print axioms column_value
end Paper7.NativeBinary
