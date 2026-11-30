import Paper7.QuantumRawEdgePort

/-! The stream enumerates the four original ports for each true
double-gate ordinal. Its entire byte sequence is the previously
defined dense D1 geometry, including both zero edge labels. -/
noncomputable section
namespace Paper7.QuantumRawEdgePort
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointFile QuantumRawEdgeRows QuantumEndpointScan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativePhysicalSlots.Stream NativeGraphTrial
def packet (l n g r:Term k):Plan k:=.seq (one l n g r false false)
  (.seq (one l n g r true false) (.seq (one l n g r false true) (one l n g r true true)))
def all_ (l n g:Term k):Plan k:=times g (packet l.up n.up g.up index)
theorem group_ {gs:List (Gate n)} (l N G R:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ) (ready:Ready gs (l.eval v) C m) (r:Fin (stages gs))
    (n_:N.eval v=n) (g_:G.eval v=stages gs) (r_:R.eval v=r.val) (cap:nodes gs<U) (x z:Basis n):
    text_ U m C (packet l N G R) v=group gs x z r.val:=by
  have cell (s out:Bool):=row_ l N G R s out v m U C ready r n_ g_ r_ cap x z
  simp only [packet,text_,cell];rfl
theorem graph_ {gs:List (Gate n)} (l N G:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ) (ready:Ready gs (l.eval v) C m)
    (n_:N.eval v=n) (g_:G.eval v=stages gs) (cap:nodes gs<U) (x z:Basis n):
    text_ U m C (all_ l N G) v=rawEdges (endpoint gs x z true) (endpoint gs x z false) (fun _=>false) (fun _=>false):=by
  have fit:G.eval v≤U:=by rw [g_];unfold nodes at cap;omega
  rw [all_,repeat_ _ _ _ _ _ _ fit,g_,blocks]
  apply List.flatMap_congr;intro r hr;let j:Fin (stages gs):=⟨r,List.mem_range.mp hr⟩
  exact group_ _ _ _ _ _ _ _ _ (by rw [Term.lifted];exact ready) j ((Term.lifted ..).trans n_) ((Term.lifted ..).trans g_) (index_value ..) cap x z
#print axioms graph_
end Paper7.QuantumRawEdgePort
end
