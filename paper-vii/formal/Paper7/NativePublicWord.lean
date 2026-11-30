import Paper7.CircuitLanguageResidueDigits
import Paper7.NativeBinaryCopy

namespace Paper7.NativePublicWord
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages.Preparation

def code (s value base:Term h):Family h:=
  .seq (ResidueDigits.code s value base)
    (ResidueSlices.paint (s.plus (.constant 1)) (ResidueDigits.limit s value base)
      (ResidueDigits.label value.up (ResidueDigits.place s value base).up (ResidueSlices.index h)))

theorem written (s value base:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((code s value base).rows v)
    (∀i:ℕ,i≤base.eval v → out i=m i) ∧
      view out ((ResidueDigits.limit s value base).eval v) (s.eval v+1)=BitStream.low (s.eval v+1) (value.eval v) []:=by
  let start:=rows 0 m ((ResidueDigits.code s value base).rows v)
  have first:=ResidueDigits.actual s value base v m
  have space:=ResidueDigits.space s value base v
  let f:Formula (h+1):=ResidueDigits.label value.up (ResidueDigits.place s value base).up (ResidueSlices.index h)
  have safe:∀i<(s.plus (.constant 1)).eval v,f.safe (extend v i) ((ResidueDigits.limit s value base).eval v):=by
    intro i hi
    apply ResidueDigits.label_safe
    simp only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    change i<s.eval v+1 at hi
    omega
  have paint:=ResidueSlices.painted (s.plus (.constant 1)) (ResidueDigits.limit s value base) f v start safe
  have values (i:Fin (s.eval v+1)):f.value (extend v i.val) start=(value.eval v).testBit i.val:=by
    have h:=ResidueDigits.label_bit value.up (ResidueDigits.place s value base).up (ResidueSlices.index h)
      (extend v i.val) start (fun nonzero=>by
        have bit:=first.1 i (by simpa only [Term.lifted] using nonzero)
        simpa only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using bit)
    simpa only [f,Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using h
  simp only [code,Family.rows,rows_append]
  exact ⟨fun i hi=>(paint.2 i (by omega)).trans (first.2 i hi),
    (low_at ..).mpr (fun i=>(paint.1 i).trans (values i))⟩

def fill (w value dst cap:Term h):Family h:=
  .seq (code (w.minus (.constant 1)) value cap)
    (copyTemplate w (ResidueDigits.limit (w.minus (.constant 1)) value cap) dst)

theorem filled (w value dst cap:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (positive:0<w.eval v) (fit:dst.eval v+w.eval v≤cap.eval v):
    let out:=rows 0 m ((fill w value dst cap).rows v)
    (∀ i:ℕ,i≤cap.eval v → (i < dst.eval v ∨ dst.eval v+w.eval v ≤ i) → out i=m i) ∧
      view out (dst.eval v) (w.eval v)=BitStream.low (w.eval v) (value.eval v) []:=by
  let start:=rows 0 m ((code (w.minus (.constant 1)) value cap).rows v)
  have first:=written (w.minus (.constant 1)) value cap v m
  have width:(w.minus (.constant 1)).eval v+1=w.eval v:=by
    change w.eval v-1+1=w.eval v
    omega
  rw [width] at first
  have space:=(ResidueDigits.space (w.minus (.constant 1)) value cap v).2
  simp only [fill,Family.rows,rows_append,copy_template]
  exact ⟨fun i hi away=>(copy_other _ _ _ _ start away).trans (first.1 i hi),
    (copy_value _ _ _ start (Or.inr (fit.trans space.le))).trans first.2⟩

end Paper7.NativePublicWord
#print axioms Paper7.NativePublicWord.filled
