import Paper7.QuadraticVerifierPhysicalGateDense
import Paper7.QuadraticVerifierPhysicalOriginalFile

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def variableCount (e : Board k):=e.W.plus e.T
def cells (e : Board k):=(arity e).times (widthT (variableCount e))
def buffer (e : Board k) (q : Term k):=(q.plus ((arity e).times (square e))).plus (cells e)
def realize (e : Board k) (q : Term k):Family k:=
  let R:=arity e;let N:=variableCount e;let dest:=buffer e q
  .seq (allJobs e q) (.seq (denseRows R N q dest) (moveDown R N dest))

theorem realize_rows (e : Board k) (q : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (dim : s.Dimensions e v) (fit : e.Fits v (q.eval v)) (raw : s.Loaded e v m):
    Bank (rows 0 m ((realize e q).rows v)) (s.rows.length*polyCells s.dimension) 0 s.rows:=by
  let N:=variableCount e;let R:=arity e;let d:=buffer e q
  let A:=allJobs e q;let B:=denseRows R N q d;let C:=moveDown R N d
  let m1:=rows 0 m (A.rows v);let m2:=rows 0 m1 (B.rows v)
  have n:N.eval v=s.dimension:=by change e.W.eval v+e.T.eval v=w+SelectedIndex.count s.cut;rw [dim.inputs,dim.cuts]
  have r:R.eval v=SelectedIndex.count s.cut+1:=by change e.T.eval v+1=_;rw [dim.cuts]
  have H:(axis e).eval v=s.dimension+1:=congrArg (·+1) n
  have sz:(cells e).eval v=s.rows.length*polyCells s.dimension:=by
    change (R.times (widthT N)).eval v=_;rw [Term.times_value,width_value,n,r,s.rows_size]
  have addr:d.eval v=q.eval v+(SelectedIndex.count s.cut+1)*((s.dimension+1)*(s.dimension+1))+s.rows.length*polyCells s.dimension:=by
    change (q.plus (R.times (square e))).eval v+(cells e).eval v=_
    rw [sz,show (q.plus (R.times (square e))).eval v=q.eval v+R.eval v*(square e).eval v from by simp only [Term.plus,Term.eval,Bin.eval,Term.times_value],r,square,Term.times_value,H]
  have filled:=cache_all e q v m s dim fit raw
  have ready:s.Cached m1 (d.eval v) (q.eval v):=by
    refine ⟨by omega,?_⟩;intro row i hi j hj
    simp only [R] at r
    have bit:=filled.1 row.val (row.isLt.trans_eq r.symm) i (hi.trans_eq H.symm) j (hj.trans_eq H.symm)
    simpa only [H] using bit
  have rows_:=dense_values R N q d v m1 s r n ready
  have copied:=copied_bank R N d v m2 s r n (by omega) rows_
  change Bank (rows 0 m ((Family.seq A (.seq B C)).rows v)) _ _ _
  simpa only [Family.rows,rows_append] using copied

theorem printer_result (s : Source w g) (N R : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (dim : N.eval v=s.dimension) (size : R.eval v=s.rows.length)
    (bank : Bank m (s.rows.length*polyCells s.dimension) 0 s.rows):
    CircuitLanguages.Preparation.FamilyFile.result (Relay.printer N R) (Relay.selection N R) v m=
      Relay.binary (Relay.exchange (Tape.summary (reduce s.dimension s.rows))):=by
  let mem:=rows 0 m ((Layout.complete N R).rows v)
  have built:=Relay.obtained N R v m
  rw [dim,size] at built
  have seen:=Layout.interpreted mem s.dimension s.rows.length 0 s.dimension s.rows rfl (Layout.computed N R v s.rows m dim size bank)
  change CircuitLanguages.Preparation.FamilyFile.result (Relay.printer N R) (Relay.selection N R) v m=Relay.binary (Relay.exchange (Layout.readFile mem s.dimension s.rows.length s.dimension 0)) at built
  rw [seen,source_result] at built;exact built

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.realize_rows
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.printer_result
