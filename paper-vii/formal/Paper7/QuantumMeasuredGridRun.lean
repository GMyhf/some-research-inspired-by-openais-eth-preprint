import Paper7.QuantumMeasuredFlags

/-! Count the real open-wire flags in their original wire order.
The same actual terminal RAM retains the measured-source mask,
the original two-gate incidence bank, and every open-wire prefix rank. -/
noncomputable section
namespace Paper7.QuantumMeasuredFlags
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointScan QuantumDoubledNames QuantumMeasuredSource
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree PermissionBareRecordRelation
open scoped Classical
theorem transfer {gs:List (Gate n)} {l c d:ℕ} {m q:ℤ→Bool} (given:Ready gs l c m) (cap:c≤d) (agree_:agree c q m):Ready gs l d q:=by
  refine ⟨given.count,?_,?_⟩
  · intro t r ht hr;obtain ⟨lt,eq⟩:=given.ranks t r ht hr;exact ⟨lt.trans_le cap,(agree_ _ lt).trans eq⟩
  · intro t ht i s;obtain ⟨lt,eq⟩:=given.marks t ht i s;exact ⟨lt.trans_le cap,(agree_ _ lt).trans eq⟩
theorem relocated {d t b:ℕ} {m q:ℤ→Bool} (span:t+d≤b) (past:agree b q m):
    agree d (QuantumShiftedTests.memory q t) (QuantumShiftedTests.memory m t):=by
  intro j hj;change q ((t:ℤ)+j)=m ((t:ℤ)+j);rw [←Nat.cast_add];exact past _ (by omega)
structure Checked (gs:List (Gate n)) (J:Finset (Fin n)) (l t b K:ℕ) (m:ℤ→Bool):Prop where
  wires:n<t
  delimiter:NativeUnaryHeader.headed m n
  before:t≤b
  budget:b+NativeGraphCounter.width n≤K
  graph:Ready gs l (K-t) (QuantumShiftedTests.memory m t)
  flags:∀i:Fin n,m (b+i.val:ℕ)=flag gs J i.val
  ranks:∀i≤n,∀j≤n,m (cell b n i j)=decide (j=PermissionExposedCompactRank.rank (flag gs J) i)
theorem computed (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (T N:Term k) (v:Fin k→ℕ)
    (T_:T.eval v=(bytes gs x z J).length) (N_:N.eval v=n):
    let src:=bytes gs x z J;let l:=(write gs x z).length;let b:=(stop T N).eval v
    Checked gs J l src.length b ((top T N).eval v) (rows 0 (memory src) ((init T N).rows v)):=by
  let src:=bytes gs x z J;let raw:=write gs x z;let t:=src.length;let l:=len T N;let d:=(bank l).eval v;let b:=(stop T N).eval v;let K:=(top T N).eval v
  let p:=open_ T.up N.up index;let m:=rows 0 (memory src) ((load T N).rows v)
  let f:=NativeGraphCounter.fill N (stop T N) (stop T N) p;let q:=rows 0 m (f.rows v)
  let endM:=rows 0 q ((PermissionBarePrefixMachine.grid (stop T N) N).rows v)
  have bv:b=t+d:=by change T.eval v+d=_;rw [T_]
  have bound_:K=b+NativeGraphCounter.width n:=by change b+(NativeGraphCounter.workspace N).eval v=_;rw [NativeGraphCounter.fee,N_]
  obtain ⟨raw_,past,ready⟩:=imported gs x z J T N v T_ N_
  obtain ⟨sz,_,sourceMask,_⟩:=layout gs x z J
  have original_ (i:Fin n): (p.holds (extend v i.val) m b)↔flag gs J i.val=true:=by
    let u:=extend v i.val
    have eqLen:(len T.up N.up).eval u=(len T N).eval v:=by simp only [len,QuantumMeasuredSource.start,Term.minus,Term.times_value,Term.plus,Term.eval,Bin.eval,u,Term.lifted]
    have data_:Ready gs ((len T.up N.up).eval u) d (QuantumShiftedTests.memory m (T.up.eval u)):=by
      rw [eqLen,←raw_,Term.lifted,T_];exact ready
    have low:n+1+i.val<t:=by change t=2*n+1+raw.length at sz;have is:=i.isLt;omega
    have eq:b=T.up.eval u+d:=by rw [bv,Term.lifted,T_]
    rw [eq];apply live_ gs J T.up N.up index u m d data_ i ((Term.lifted ..).trans N_) (index_value ..) (by rw [Term.lifted,T_];exact low) ((past _ low).trans (sourceMask i))
  obtain ⟨frozen,assigned⟩:=NativeGraphCounter.filled N (stop T N) (stop T N) p v m le_rfl
  have flags_ (j:ℕ) (hj:j<N.eval v):q (b+j:ℕ)=flag gs J j:=by
    let i:Fin n:=⟨j,N_ ▸ hj⟩
    exact (assigned j hj).trans (NativePhysicalSlots.Stream.determined _ _ (original_ i))
  obtain ⟨keep,grid⟩:=PermissionBarePrefixMachine.generated (stop T N) N v q (flag gs J) flags_
  have below (a:ℕ) (ha:a<b):endM a=m a:=(keep a (ha.trans_le (Nat.le_add_right _ _))).trans (frozen a ha)
  have bankSafe:=relocated (d:=d) (t:=t) (q:=endM) (m:=m) bv.symm.le below
  have nt:n<t:=by change t=2*n+1+raw.length at sz;omega
  have header:=((layout gs x z J).2.2.2 n).mpr rfl
  have saved (a:ℕ) (ha:a<t):endM a=memory src a:=(below a (by omega)).trans (past a ha)
  have delimiter:NativeUnaryHeader.headed endM n:=⟨fun a ha=>(saved a (ha.trans nt)).trans (header.1 a ha),(saved n nt).trans header.2⟩
  have before:t≤b:=bv ▸ Nat.le_add_right t d
  have after:d≤K-t:=by rw [bound_,bv];omega
  have graph_:Ready gs raw.length (K-t) (QuantumShiftedTests.memory endM t):=transfer ready after bankSafe
  dsimp only;simp only [init,NativeGraphCounter.count,Family.rows,rows_append]
  refine ⟨nt,delimiter,before,bound_.symm.le,graph_,?_,?_⟩
  · intro i;have hi:i.val<N.eval v:=N_.symm ▸ i.isLt
    exact (keep _ (by change b+i.val<b+N.eval v;omega)).trans (flags_ i.val hi)
  · intro i hi j hj;have h:=grid i (N_.symm ▸ hi) j (N_.symm ▸ hj)
    simpa only [cell,PermissionBarePrefixMachine.gridA,PermissionBarePrefixMachine.wide,PermissionBarePrefixMachine.unitA,PermissionBarePrefixMachine.base,Term.plus,Term.eval,Bin.eval,N_] using h
#print axioms computed
end Paper7.QuantumMeasuredFlags
end
