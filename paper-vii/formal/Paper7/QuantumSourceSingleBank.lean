import Paper7.QuantumShiftedTests
import Paper7.NativeFamilySubcall
import Paper7.QuantumEndpointScan

/-! A complete finite tape inside a larger input can run any fixed
one-register program. The gate counter and its original incidence
bits are then transferred through ordinary address equality. -/
namespace Paper7.QuantumSourceSingleBank
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
theorem copy (F:Family 1) (T src l live:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool)
    (len:l.eval v=xs.length) (fit:src.eval v+l.eval v≤T.eval v) (load:view m (src.eval v) (l.eval v)=xs):
    let f:=NativeFamilySubcall.code F (fun _=>l) l src T live;let q:=rows 0 m (f.rows v)
    agree (T.eval v) q m ∧ agree (live.eval v) (QuantumShiftedTests.memory q (T.eval v)) (rows 0 (memory xs) (F.rows (fun _=>xs.length))):=by
  obtain ⟨old,as_⟩:=NativeFamilySubcall.value F (fun _=>l) l src T live v m xs len fit load
  refine ⟨old,?_⟩;intro j hj
  have xy:=as_ j (hj.trans (NativeFamilySubcall.live_bound ..))
  have eq:Family.Window.args (fun _:Fin 1=>l) v=(fun _:Fin 1=>xs.length):=funext (fun _=>len)
  rw [eq] at xy
  simpa only [QuantumShiftedTests.memory,Nat.cast_add] using xy
theorem transport {gs:List (QuantumCircuit.Gate n)} {l C:ℕ} {a b:ℤ→Bool}
    (data_:QuantumEndpointScan.Ready gs l C a) (same:agree C b a):QuantumEndpointScan.Ready gs l C b:=by
  refine ⟨data_.count,?_,?_⟩
  · intro t j ht hj;obtain ⟨h,f⟩:=data_.ranks t j ht hj;exact ⟨h,(same _ h).trans f⟩
  · intro t ht i s;obtain ⟨h,f⟩:=data_.marks t ht i s;exact ⟨h,(same _ h).trans f⟩
#print axioms copy
end Paper7.QuantumSourceSingleBank
