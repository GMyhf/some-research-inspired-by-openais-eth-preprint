import Paper7.QuantumDoubledOldStream
import Paper7.QuantumDoubledEndStream
import Paper7.QuantumGraphCounters

/-! All four groups of doubled edges belong to the same initialized
source tape. The measured gate and output counts are read from the
same incidence and prefix-rank banks before the two layers are emitted. -/
noncomputable section
namespace Paper7.QuantumDoubledStream
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumEndpointScan QuantumDoubledNames QuantumRawEdgeRows
open QuantumMeasuredFlags QuantumMeasuredSelections QuantumMeasuredSource NativePhysicalSlots.Stream NativeGraphTrial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativeBinary
def all_ (T l N G O B:Term k):Plan k:=.seq (.seq (internal T l N G O false) (internal T l N G O true))
  (.seq (finals N G O B false) (finals N G O B true))
def finalCount (T l N G B:Term k):Plan k:=select_ (selectRank B.up N.up N.up index)
  (all_ T.up l.up N.up G.up index B.up)
def gateCount (T l N B:Term k):Plan k:=select_ (QuantumShiftedTests.lift_ T.up (QuantumGraphCounters.count_ l.up index))
  (finalCount T.up l.up N.up index B.up)
theorem all_rows {gs:List (Gate n)} {J:Finset (Fin n)} (T l N G O B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (c:Checked gs J (l.eval v) (T.eval v) (B.eval v) C m) (n_:N.eval v=n) (g_:G.eval v=stages gs)
    (o_:O.eval v=opens gs J) (cap:nodes gs+nodes gs+opens gs J<U) (x z:Basis n):
    text_ U m C (all_ T l N G O B) v=rawEdges (Lname gs x z J) (Rname gs x z J) (fun _=>false) (fun _=>false):=by
  have old (s:Bool):=internal_ T l N G O s v m U C (B.eval v) c n_ g_ o_ cap x z
  have ends (s:Bool):=last_rows N G O B s v m U C c n_ g_ o_ cap x z
  simp only [all_,text_,old,ends,whole]
theorem exact_final {gs:List (Gate n)} {J:Finset (Fin n)} (T l N G B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (c:Checked gs J (l.eval v) (T.eval v) (B.eval v) C m) (n_:N.eval v=n) (g_:G.eval v=stages gs)
    (cap:nodes gs+nodes gs+opens gs J<U) (x z:Basis n):
    text_ U m C (finalCount T l N G B) v=rawEdges (Lname gs x z J) (Rname gs x z J) (fun _=>false) (fun _=>false):=by
  have next_ (j:ℕ):Checked gs J (l.up.eval (extend v j)) (T.up.eval (extend v j)) (B.up.eval (extend v j)) C m:=by
    simp only [Term.lifted];exact c
  let f:=opens gs J
  rw [finalCount,selected_ _ _ _ _ _ f _ (by omega) (by
    intro j _;let u:=extend v j
    have Nv:N.up.eval u=n:=(Term.lifted ..).trans n_
    have idx:index.eval u=j:=index_value v j
    simpa only [idx,Nv] using rank_ B.up N.up N.up index u m C (next_ j) Nv Nv.le)]
  exact all_rows T.up l.up N.up G.up index B.up (extend v f) m U C (next_ f) ((Term.lifted ..).trans n_) ((Term.lifted ..).trans g_) (index_value ..) cap x z
theorem exact_gate {gs:List (Gate n)} {J:Finset (Fin n)} (T l N B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (c:Checked gs J (l.eval v) (T.eval v) (B.eval v) C m) (n_:N.eval v=n)
    (cap:nodes gs+nodes gs+opens gs J<U) (x z:Basis n):
    text_ U m C (gateCount T l N B) v=rawEdges (Lname gs x z J) (Rname gs x z J) (fun _=>false) (fun _=>false):=by
  have next_ (j:ℕ):Checked gs J (l.up.eval (extend v j)) (T.up.eval (extend v j)) (B.up.eval (extend v j)) C m:=by
    simp only [Term.lifted];exact c
  have tC:T.eval v≤C:=c.before.trans ((Nat.le_add_right ..).trans c.budget)
  let g:=stages gs
  have bound:g<U:=by unfold nodes at cap;omega
  rw [gateCount,selected_ _ _ _ _ _ g _ bound (by
    intro j _;let u:=extend v j;have address:T.up.eval u+(C-T.eval v)=C:=by rw [Term.lifted];omega
    rw [←address,QuantumShiftedTests.interpreted]
    have old:Ready gs (l.up.eval u) (C-T.eval v) (QuantumShiftedTests.memory m (T.up.eval u)):=by
      simp only [u,Term.lifted];exact c.graph
    have idx:index.eval u=j:=index_value v j
    simpa only [idx] using QuantumGraphCounters.total l.up index u _ (C-T.eval v) old)]
  exact exact_final T.up l.up N.up index B.up (extend v g) m U C (next_ g)
    ((Term.lifted ..).trans n_) (index_value ..) cap x z
#print axioms exact_gate
end Paper7.QuantumDoubledStream
end
