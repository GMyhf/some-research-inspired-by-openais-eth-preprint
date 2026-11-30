import Paper7.NativeBinaryReverse
import Paper7.NativeEuclidRound

namespace Paper7.NativePositiveOutput
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def family (w a d:Term h):Family h:=
  .seq (NativeBinaryReverse.code w a (d.plus (.constant 1)))
    (gateTemplate (.constant 0) (.constant 0) d (fun _ _=>false))

theorem written (w a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (D:ℕ)
    (fit:a.eval v+w.eval v≤d.eval v)
    (raw:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) D []):
    let out:=rows 0 m ((family w a d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      view out (d.eval v) (w.eval v+1)=false::(BitStream.low (w.eval v) D []).reverse:=by
  let one:=rows 0 m ((NativeBinaryReverse.code w a (d.plus (.constant 1))).rows v)
  let out:=writeRow 0 one (gate 0 0 (d.eval v) (fun _ _=>false))
  have rev:=NativeBinaryReverse.reversed w a (d.plus (.constant 1)) v m
    (by change a.eval v+w.eval v≤d.eval v+1;omega)
  have body:view one (d.eval v+1) (w.eval v)=(BitStream.low (w.eval v) D []).reverse:=rev.1.trans (congrArg List.reverse raw)
  have old:∀i:ℕ,i<d.eval v → out i=m i:=by
    intro i hi
    dsimp only [out]
    rw [gate_value,if_neg (by omega)]
    exact rev.2 i (by change i<d.eval v+1;omega)
  have tail_:view out (d.eval v+1) (w.eval v)=view one (d.eval v+1) (w.eval v):=by
    apply view_congr
    intro i _
    dsimp only [out]
    rw [gate_value,if_neg (by omega)]
  have all_:view out (d.eval v) (w.eval v+1)=false::(BitStream.low (w.eval v) D []).reverse:=by
    rw [view,tail_,body]
    have head_:out (d.eval v)=false:=by simp only [out,gate_value,if_true]
    rw [head_]
  simp only [family,Family.rows,rows_append,gateTemplate,Term.eval,rows]
  exact ⟨old,all_⟩

end Paper7.NativePositiveOutput
#print axioms Paper7.NativePositiveOutput.written
