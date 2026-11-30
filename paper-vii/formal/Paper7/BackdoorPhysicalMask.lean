import Paper7.BackdoorPhysicalHop

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
open Logic CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def buildHop (F:File k) (G:Command k) (live scratch:Term k):Family k:=
  lineWrite (F.N.plus (.constant 1)) scratch (newField F.up G.up live.up (last k))
def commitHop (F:File k) (G:Command k) (live scratch:Term k):Family k:=
  .seq (buildHop F G live scratch) (CircuitBlocks.Feedback.Search.copy (F.N.plus (.constant 1)) scratch live)

theorem built {F:File k} {G:Command k} {L:Input n r} {A:Support n} {s:State n} {d:Fin 3}
    (live scratch:Term k) (R:Read F v m (scratch.eval v) L s.2) (H:Ready G v m (scratch.eval v) A d)
    (within:live.eval v<scratch.eval v) (lbit:m (live.eval v)=s.1):
    let out:=rows 0 m ((buildHop F G live scratch).rows v)
    Line out (scratch.eval v) (n+1) (field (step L A d s)) ∧ agree (scratch.eval v) out m:=by
  let N:=F.N.plus (.constant 1);have size:N.eval v=n+1:=congrArg (·+1) R.nval
  rw [←size];apply line_result;intro i hi
  have known:=new_field (R.up i) (H.up i) live.up (last k) (by rwa [Term.lifted]) (by rwa [Term.lifted])
    (by rw [last_value];exact hi.trans_eq size)
  simpa only [last_value] using known

theorem committed {F:File k} {G:Command k} {L:Input n r} {A:Support n} {s:State n} {d:Fin 3}
    (live scratch:Term k) (R:Read F v m (scratch.eval v) L s.2) (H:Ready G v m (scratch.eval v) A d)
    (room:live.eval v+1+n≤scratch.eval v) (lbit:m (live.eval v)=s.1):
    let out:=rows 0 m ((commitHop F G live scratch).rows v)
    out (live.eval v)=(step L A d s).1 ∧ Line out (live.eval v+1) n (memAt (step L A d s).2) ∧
    (∀j:ℕ,j<scratch.eval v → j<live.eval v ∨ live.eval v+1+n≤j → out j=m j):=by
  let N:=F.N.plus (.constant 1);let mid:=rows 0 m ((buildHop F G live scratch).rows v)
  let out:=rows 0 mid ((CircuitBlocks.Feedback.Search.copy N scratch live).rows v)
  have size:N.eval v=n+1:=congrArg (·+1) R.nval
  obtain ⟨row_,pre⟩:=built live scratch R H (by omega) lbit
  obtain ⟨copied,same⟩:=CircuitBlocks.Feedback.Search.copied N scratch live v mid (by rw [size];omega)
  have part (j:ℕ) (hj:j<n+1):out (live.eval v+j:ℕ)=field (step L A d s) j:=(copied j (hj.trans_eq size.symm)).trans (row_ j hj)
  simp only [commitHop,Family.rows,rows_append]
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.add_zero,field,if_true] using part 0 (by omega)
  · intro i hi
    have eq:live.eval v+1+i=live.eval v+(i+1):=by omega
    rw [eq];simpa only [field,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] using part (i+1) (by omega)
  · intro j bound apart;exact (same j (by rw [size];rcases apart with h|h <;>omega)).trans (pre j bound)

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.committed
