import Paper7.NativePublicBinaryField
import Paper7.NativeBinaryCopy

/-! An ordinary Pascal computation materializes a bounded numerical
parameter in little-endian binary, at an address independent of that
parameter. Large integers are never supplied to this unary routine. -/
namespace Paper7.NativeSmallBinary
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation

def bits (s n b:Term k):Family k:=
  .seq (ResidueDigits.code s n b)
    (ResidueSlices.paint (s.plus (.constant 1)) (ResidueDigits.limit s n b)
      (ResidueDigits.label n.up (ResidueDigits.place s n b).up (ResidueSlices.index k)))

theorem generated (s n b:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((bits s n b).rows v)
    view out ((ResidueDigits.limit s n b).eval v) (s.eval v+1)=BitStream.low (s.eval v+1) (n.eval v) [] ∧
      ∀j:ℕ,j≤b.eval v→ out j=m j:=by
  let mid:=rows 0 m ((ResidueDigits.code s n b).rows v)
  have initial:=ResidueDigits.actual s n b v m
  have space:=ResidueDigits.space s n b v
  have saf (j:ℕ) (hj:j<(s.plus (.constant 1)).eval v):
      (ResidueDigits.label n.up (ResidueDigits.place s n b).up (ResidueSlices.index k)).safe
        (extend v j) ((ResidueDigits.limit s n b).eval v):=by
    apply ResidueDigits.label_safe
    simp only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    change j<s.eval v+1 at hj
    omega
  obtain ⟨digits,old⟩:=ResidueSlices.painted (s.plus (.constant 1)) (ResidueDigits.limit s n b)
    (ResidueDigits.label n.up (ResidueDigits.place s n b).up (ResidueSlices.index k)) v mid saf
  dsimp only
  simp only [bits,Family.rows,rows_append]
  constructor
  · apply (low_at ..).mpr
    intro i
    apply (digits i).trans
    have h:=ResidueDigits.label_bit n.up (ResidueDigits.place s n b).up (ResidueSlices.index k)
      (extend v i.val) mid (by
        intro nz
        simpa only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using
          initial.1 i (by simpa only [Term.lifted] using nz))
    simpa only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using h
  · intro j hj
    exact (old j (by omega)).trans (initial.2 j hj)

def into (s n b dst:Term k):Family k:=
  .seq (bits s n b) (copyTemplate (s.plus (.constant 1)) (ResidueDigits.limit s n b) dst)

theorem written (s n b dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (space:dst.eval v+(s.eval v+1)≤b.eval v):
    let out:=rows 0 m ((into s n b dst).rows v)
    view out (dst.eval v) (s.eval v+1)=BitStream.low (s.eval v+1) (n.eval v) [] ∧
      ∀j:ℕ,j<dst.eval v→ out j=m j:=by
  let mid:=rows 0 m ((bits s n b).rows v)
  have h:=generated s n b v m
  have bound:=ResidueDigits.space s n b v
  dsimp only
  simp only [into,Family.rows,rows_append,copy_template,Term.plus,Term.eval,Bin.eval]
  constructor
  · exact (copy_value (s.eval v+1) ((ResidueDigits.limit s n b).eval v) (dst.eval v) mid
      (Or.inr (by omega))).trans h.1
  · intro j hj
    exact (copy_other _ _ _ j mid (Or.inl hj)).trans (h.2 j (by omega))

end Paper7.NativeSmallBinary
#print axioms Paper7.NativeSmallBinary.written
