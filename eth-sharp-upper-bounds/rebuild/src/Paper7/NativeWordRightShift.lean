import Paper7.NativeRadixEvaluate

namespace Paper7.NativeWordRightShift
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation

def digit (w a:Term h):Formula (h+1):=
  .branch ((ResidueSlices.index h).plus (.constant 1)) w.up (.fixed false)
    (.bit (a.up.plus ((ResidueSlices.index h).plus (.constant 1))))
def program (w a d:Term h):Family h:=ResidueSlices.paint w d (digit w a)

theorem shifted (w a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (D:ℕ)
    (small:D<2^w.eval v) (fit:a.eval v+w.eval v≤d.eval v)
    (raw:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) D []):
    let out:=rows 0 m ((program w a d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      view out (d.eval v) (w.eval v)=BitStream.low (w.eval v) (D/2) []:=by
  have safe:∀i<w.eval v,(digit w a).safe (extend v i) (d.eval v):=by
    intro i hi
    simp only [digit,Formula.safe,Formula.tree,Term.plus,Term.eval,Bin.eval,Term.lifted,
      ResidueSlices.index,extend,Fin.lastCases_last]
    split
    · trivial
    · change a.eval v+(i+1)<d.eval v
      omega
  have result:=ResidueSlices.painted w d (digit w a) v m safe
  refine ⟨result.2,(low_at ..).mpr ?_⟩
  intro j
  apply (result.1 j).trans
  rw [Nat.testBit_div_two]
  simp only [digit,UniformTableau.branch_value,Term.plus,Term.eval,Bin.eval,Term.lifted,
    ResidueSlices.index,extend,Fin.lastCases_last]
  by_cases last_:j.val+1=w.eval v
  · rw [if_pos last_,last_,Nat.testBit_lt_two_pow small]
    rfl
  · rw [if_neg last_,UniformTableau.bit_value]
    simp only [Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]
    exact (low_at ..).mp raw ⟨j.val+1,by have:=j.isLt;omega⟩

end Paper7.NativeWordRightShift
#print axioms Paper7.NativeWordRightShift.shifted
