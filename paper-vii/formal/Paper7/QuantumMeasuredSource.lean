import Paper7.QuantumMeasuredSourceBytes
import Paper7.QuantumSourceSingleBank

/-! The original Boolean measurement mask and the unchanged circuit
form one bare input. The machine keeps those mask bits and copies the
actual circuit into a clean workspace before computing all its
incidences; the public wire count comes from the first real delimiter. -/
namespace Paper7.QuantumMeasuredSource
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointScan QuantumEndpointBank
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized Counter ReductionLanguages
theorem imported (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (T N:Term k) (v:Fin k→ℕ) (T_:T.eval v=(bytes gs x z J).length) (N_:N.eval v=n):
    let b:=bytes gs x z J;let l:=(write gs x z).length;let m:=rows 0 (memory b) ((load T N).rows v)
    let C:=(bank (len T N)).eval v
    l=(len T N).eval v ∧ agree b.length m (memory b) ∧
      Ready gs l C (QuantumShiftedTests.memory m b.length):=by
  let b:=bytes gs x z J;let raw:=write gs x z;let L:=raw.length;let t:=b.length;let l:=len T N;let src:=memory b
  let q:=rows 0 src ((load T N).rows v);let dst:=(bank l).eval v;let a:=QuantumShiftedTests.memory q t
  obtain ⟨total,bytes_,_,_⟩:=layout gs x z J
  change T.eval v=t at T_;change t=2*n+1+L at total
  have offset:(start N).eval v=2*n+1:=by simp only [start,Term.plus,Term.times_value,Term.eval,Bin.eval,N_]
  have rawLen:l.eval v=L:=by change T.eval v-(start N).eval v=L;rw [T_,offset,total,Nat.add_sub_cancel_left]
  have room:(start N).eval v+l.eval v≤T.eval v:=by rw [offset,rawLen,T_,total]
  have spec:view src ((start N).eval v) (l.eval v)=raw:=by rw [offset,rawLen];exact bytes_
  have bank_:dst=QuantumEndpointBank.bound.eval (fun _:Fin 1=>L):=by
    rw [show dst=(Family.Window.term (fun _:Fin 1=>l) QuantumEndpointBank.bound).eval v from rfl,Family.Window.term_value]
    exact congrArg (fun p=>QuantumEndpointBank.bound.eval p) (funext (fun _=>rawLen))
  obtain ⟨past,closed⟩:=QuantumSourceSingleBank.copy shared T (start N) l (bank l) v src raw rawLen room spec
  change agree (T.eval v) q src at past
  change agree dst (QuantumShiftedTests.memory q (T.eval v)) (readM gs x z) at closed
  rw [T_] at past closed
  have prior:Ready gs L dst (readM gs x z):=bank_.symm ▸ QuantumEndpointScan.original gs x z
  change L=l.eval v ∧ agree t q src ∧ Ready gs L dst a
  exact ⟨rawLen.symm,past,QuantumSourceSingleBank.transport prior closed⟩
#print axioms imported
end Paper7.QuantumMeasuredSource
