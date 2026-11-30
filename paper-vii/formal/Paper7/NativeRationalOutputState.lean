import Paper7.NativeRationalOutputFile

set_option maxHeartbeats 1600000

namespace Paper7.NativeRationalOutputFile
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem computed (B H R:ℕ) (m:ℤ→Bool) (small:R≤2^precision B H)
    (input:view m 0 (NativeRational.wordWidth (precision B H))=
      BitStream.low (NativeRational.wordWidth (precision B H)) R []):
    view (rows 0 m (routine.rows (params B H))) (outputT.eval (params B H)) (sizeT.eval (params B H))=
      NativeRationalRescale.result (NativeRational.wordWidth (precision B H)) H (selected B H R):=by
  let v:=params B H
  let one:=rows 0 m (first.rows v)
  have wv:widthT.eval v=NativeRational.wordWidth (precision B H):=width_value B H
  have fv:first.rows v=NativeRationalOriginalState.routine.rows (NativeRationalOriginalState.params (precision B H) (B+H)):=by
    rw [first,Family.Window.zero_rows,arguments_value]
  have rv:rawT.eval v=NativeRationalOriginalState.outputT.eval (NativeRationalOriginalState.params (precision B H) (B+H)):=by
    rw [rawT,Family.Window.term_value,arguments_value]
  have pair:view one (rawT.eval v) (2*widthT.eval v)=NativeRational.pairBits (widthT.eval v) (selected B H R):=by
    rw [wv,rv]
    dsimp only [one]
    rw [fv]
    exact NativeRationalOriginalState.computed (precision B H) (B+H) R m small (by unfold precision;omega) input
  have correct:=NativeRationalRescale.computed widthT (.var 1:Term 2) rawT outputT v one (selected B H R)
    (by simp only [outputT,Term.plus,Term.eval,Bin.eval,Term.times_value];exact le_rfl) pair
  have hv:(Term.var (1:Fin 2)).eval v=H:=rfl
  have sv:sizeT.eval v=widthT.eval v+(H+widthT.eval v):=rfl
  rw [wv,hv] at correct
  rw [routine,Family.rows,rows_append,sv,wv]
  exact correct.2

end Paper7.NativeRationalOutputFile
#print axioms Paper7.NativeRationalOutputFile.computed
