import Paper7.NativeDfsReplayExport
import Paper7.NativeDfsReplayRequest

/-! The physically repeated two-register machine prints and rewinds
one copy of the program and returns the selected finite RAM window
with a delimiter, even if the selected field contains only zeros. -/
namespace Paper7.NativeDfsReplayExport
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitBlocks CircuitBlocks.Boundary.BlockEntry QuadraticVerifier.RankReduction.Physical
open Walsh Walsh.Replay

def engine (F:Family k) (a W:Term k):Family 2:=PackedReplay.reduced (program F a W)

theorem counted (F:Family k) (a W:Term k):∃C e:ℕ,∀(v:Fin k→ℕ) (N:ℕ),
    (Request.base k).eval v≤N→(Request.number k).eval v≤N→∀(xs:List Bool) (p:ℕ),
    let m:=memory xs;let old:=iterateRows (F.rows v) m;let h:=W.eval v
    let B:=(Request.base k).eval v;let c:=(Request.number k).eval v
    let ans:=Exported.word (view (old (p+1)) (a.eval v) h)
    m 0=false→(∀j<p,old (j+1) 0=false) → old (p+1) 0=true→
    ∃u,u≤(p+2)*(C*(N+1)^e) ∧ Stream.CountRun (engine F a W) (PackedReplay.pairValues B c) m u (C*(N+1)^e) 1 (h+1+h) ans:=by
  obtain ⟨C,e,replay⟩:=Replay.uniform (engine F a W)
  refine ⟨C,e,?_⟩;intro v N hb hc xs p m old h B c ans init again stop
  let z:=PackedReplay.pairValues B c
  have eq_:((engine F a W).rows z)=(program F a W).rows v:=by
    unfold engine z c;rw [Request.value];exact PackedReplay.reduced_rows _ _ _ (Request.small v)
  have bounds (j:Fin 2):z j≤N:=by fin_cases j <;> first | exact hb | exact hc
  have early (j:ℕ) (hj:j<p):iterateRows ((engine F a W).rows z) m (j+1) 0=false:=by
    rw [eq_];exact (iteration F a W v m p again (j+1) hj 0 (Nat.zero_le _)).trans (again j hj)
  have last_:=terminal F a W v m p again stop
  have final_:iterateRows ((engine F a W).rows z) m (p+1) 0=true:=by rw [eq_];exact last_.1
  obtain ⟨t,fee,out⟩:=replay z N bounds p m init early final_
  refine ⟨t,fee,Stream.from_replay _ _ _ _ _ _ _ _ _ out ?_⟩
  rw [eq_];exact last_.2

end Paper7.NativeDfsReplayExport
#print axioms Paper7.NativeDfsReplayExport.counted
