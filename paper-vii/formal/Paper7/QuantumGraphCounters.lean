import Paper7.QuantumEndpointScan
import Paper7.PermissionBareRecordAtoms

/-! Both public dimensions of the compact graph are measured from
the real original file. The unary input delimiter and the last
prefix counter yield the exact wire and two-gate counts, including
the empty-circuit case. -/
namespace Paper7.QuantumGraphCounters
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointScan QuantumEndpointBank
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
def head_ (l t:Term k):Rel k:=.and (lt_ t l) (PermissionBareRecordRelation.embed (NativeUnaryHeader.test t))
def count_ (l t:Term k):Rel k:=.and (lt_ t (inc l)) (rank l l t)
theorem header_ (gs:List (Gate n)) (x z:Basis n) (j:ℕ) (hj:j<(write gs x z).length):
    NativeUnaryHeader.headed (readM gs x z) j↔j=n:=by
  let bs:=write gs x z;let m:=memory bs;let q:=readM gs x z
  have agrees:= (content gs x z).1
  have h:NativeUnaryHeader.headed q j↔NativeUnaryHeader.headed m j:=by
    change ((∀a<j,q a=true)∧q j=false)↔((∀a<j,m a=true)∧m j=false)
    rw [show q j=m j from agrees _ hj]
    exact and_congr_left (fun _=>forall_congr' (fun a=>forall_congr' (fun ha=>Eq.congr_left (agrees a (ha.trans hj)))))
  rw [h];change NativeUnaryHeader.headed (memory (write gs x z)) j↔_
  simpa only [QuantumCircuitFile.write,List.append_assoc,List.cons_append,List.nil_append] using
    NativeUnaryHeader.unique_ j n (List.ofFn x++List.ofFn z++gs.flatMap QuantumCircuitFile.record)
theorem source (gs:List (Gate n)) (x z:Basis n) (l t:Term k) (v:Fin k→ℕ) (C:ℕ)
    (len:l.eval v=(write gs x z).length) (room:l.eval v≤C):
    (head_ l t).holds v (readM gs x z) C↔t.eval v=n:=by
  have ns:n<(write gs x z).length:=by rw [length_];omega
  change (_∧_)↔_
  have less__: (lt_ t l).holds v (readM gs x z) C↔t.eval v<l.eval v:=less_ .. 
  rw [less__];by_cases lt:t.eval v<l.eval v
  · rw [and_iff_right lt,PermissionBareRecordRelation.embedded _ _ _ _ (NativeUnaryHeader.safe _ _ _ (lt.trans_le room)),NativeUnaryHeader.tested]
    exact header_ gs x z _ (len ▸ lt)
  · simp only [lt,false_and];exact (iff_false_intro (by intro same;rw [same,len] at lt;exact lt ns)).symm
theorem total {gs:List (Gate n)} (l t:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (data_:Ready gs (l.eval v) C m):
    (count_ l t).holds v m C↔t.eval v=stages gs:=by
  have h:stages gs≤l.eval v:=(stages_le _).trans data_.count
  change (_∧_)↔_
  have less__: (lt_ t (inc l)).holds v m C↔t.eval v<l.eval v+1:=less_ .. 
  rw [less__];by_cases fit:t.eval v≤l.eval v
  · rw [and_iff_right (show t.eval v<l.eval v+1 from Nat.lt_succ_of_le fit),rank_ok _ _ _ _ _ _ data_ le_rfl fit,List.take_of_length_le data_.count]
  · simp only [Nat.lt_succ_iff,fit,false_and];exact (iff_false_intro (by omega)).symm
#print axioms source
end Paper7.QuantumGraphCounters
