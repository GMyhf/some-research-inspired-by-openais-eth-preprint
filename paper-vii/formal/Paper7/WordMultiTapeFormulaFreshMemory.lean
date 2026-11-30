import Paper7.WordMultiTapeFormulaFresh

/-! A template's actual mutable evaluator conforms to the same fresh
forward assignment proof even when a larger enclosing calculation
reserves its scratch farther above the newly computed interval. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree
open Interpreter CounterCode.Stmt.Emitter

theorem fresh_memory (c : Schema k) (v : Fin k→ℕ) (t : Term k) (m ref_ : ℤ→Bool) (b : ℕ)
    (order : (c.tasks v).map Assignment.dst=List.range' b (c.tasks v).length)
    (back : ∀a∈c.tasks v,a.expr.above a.dst) (meaning : ∀a∈c.tasks v,a.expr.value ref_=ref_ a.dst)
    (initial : agree b m ref_) (cap : b+(c.tasks v).length≤t.eval v) :
    agree (b+(c.tasks v).length) (rows 0 m ((c.compile t).rows v)) ref_:=by
  have valid (a : Assignment) (mem : a∈c.tasks v) : a.valid (t.eval v):=by
    have live:=List.mem_map_of_mem (f:=Assignment.dst) mem
    rw [order,List.mem_range'_1] at live
    have fit:=live.2.trans_le cap
    exact ⟨fit,a.expr.increase fit.le (back a mem)⟩
  have real:=compiled_stream (c.tasks v) (t.eval v) m m (fun _ _=>rfl) valid
  have target:=prefix_writes (c.tasks v) b m ref_ order back meaning initial
  intro i lower
  rw [c.emits]
  exact (real i (lower.trans_le cap)).trans (target i lower)

end Paper7.WordSimulation.MultiTape.BooleanTree
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.fresh_memory
