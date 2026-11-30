import Paper7.NativeBinaryAddTemplate

namespace Paper7.NativeBitResultStore
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def program (F:Family h) (answer dst:Term h) (f:Bool→Bool):Family h:=
  .seq F (gateTemplate answer answer dst (fun b _=>f b))

theorem stored (F:Family h) (answer dst:Term h) (f:Bool→Bool) (v:Fin h→ℕ) (m:ℤ→Bool) (b:Bool)
    (old:∀i:ℕ,i<dst.eval v → rows 0 m (F.rows v) i=m i)
    (value:rows 0 m (F.rows v) (answer.eval v)=b):
    let out:=rows 0 m ((program F answer dst f).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ out (dst.eval v)=f b:=by
  let mid:=rows 0 m (F.rows v)
  simp only [program,Family.rows,rows_append,gateTemplate,rows]
  constructor
  · intro i hi
    change writeRow 0 mid (gate (answer.eval v) (answer.eval v) (dst.eval v) (fun b _=>f b)) i=m i
    rw [gate_value,if_neg (by omega:(i:ℤ)≠dst.eval v)]
    exact old i hi
  · change writeRow 0 mid (gate (answer.eval v) (answer.eval v) (dst.eval v) (fun b _=>f b)) (dst.eval v)=f b
    rw [gate_value,if_pos rfl]
    exact congrArg f value

end Paper7.NativeBitResultStore
#print axioms Paper7.NativeBitResultStore.stored
