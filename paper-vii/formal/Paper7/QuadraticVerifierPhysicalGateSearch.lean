import Paper7.QuadraticVerifierPhysicalGateDispatch

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def widths (N W G T : Term k):Family k:=
  .each (Walsh.successor N) (attempt N.up W.up G.up T.up (last k))
def cuts (N W G : Term k):Family k:=
  .each (Walsh.successor N) (widths N.up W.up G.up (last k))
def gates (N W : Term k):Family k:=
  .each (Walsh.successor N) (cuts N.up W.up (last k))
def search (N : Term k):Family k:=
  .each (Walsh.successor N) (gates N.up (last k))

theorem search_widths (N W G T : Term k) (v : Fin k→ℕ) (s : Source w g) (size:N.eval v=s.prefix_):
    Transfer (widths N W G T) v s.Original s.Found (∃b<N.eval v+1,s.Named (W.eval v) (G.eval v) (T.eval v) b):=by
  apply search_loop;intro b _
  simpa only [Term.lifted,last_value] using single N.up W.up G.up T.up (last k) (CounterCode.Stmt.Emitter.extend v b) s ((Term.lifted ..).trans size)
theorem search_cuts (N W G : Term k) (v : Fin k→ℕ) (s : Source w g) (size:N.eval v=s.prefix_):
    Transfer (cuts N W G) v s.Original s.Found (∃t<N.eval v+1,∃b<N.eval v+1,s.Named (W.eval v) (G.eval v) t b):=by
  apply search_loop;intro t _
  simpa only [Term.lifted,last_value] using search_widths N.up W.up G.up (last k) (CounterCode.Stmt.Emitter.extend v t) s ((Term.lifted ..).trans size)
theorem search_gates (N W : Term k) (v : Fin k→ℕ) (s : Source w g) (size:N.eval v=s.prefix_):
    Transfer (gates N W) v s.Original s.Found (∃h<N.eval v+1,∃t<N.eval v+1,∃b<N.eval v+1,s.Named (W.eval v) h t b):=by
  apply search_loop;intro h _
  simpa only [Term.lifted,last_value] using search_cuts N.up W.up (last k) (CounterCode.Stmt.Emitter.extend v h) s ((Term.lifted ..).trans size)
theorem search_result (N : Term k) (v : Fin k→ℕ) (s : Source w g) (m : ℤ→Bool) (size:N.eval v=s.prefix_)
    (raw:s.Original m):s.Found (rows 0 m ((search N).rows v)):=by
  have transfer:=search_loop (Walsh.successor N) (gates N.up (last k)) v s.Original s.Found
    (fun i=>∃h<N.eval v+1,∃t<N.eval v+1,∃b<N.eval v+1,s.Named i h t b) (by
      intro i _
      simpa only [Term.lifted,last_value] using search_gates N.up (last k) (CounterCode.Stmt.Emitter.extend v i) s ((Term.lifted ..).trans size))
  have n:=listed_length s;change s.prefix_=w+1+s.spelling.length at n
  obtain ⟨b,g_⟩:=width_bound s;have t:=SelectedIndex.count_le s.cut
  exact (transfer m raw).2 (Or.inr ⟨w,by change w<N.eval v+1;omega,g,by omega,SelectedIndex.count s.cut,by omega,CircuitEncoding.Code.width w g,by omega,rfl,rfl,rfl,rfl⟩)

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.search_result
