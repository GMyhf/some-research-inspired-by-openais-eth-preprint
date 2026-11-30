import Paper7.QuantumDoubledRawRows
import Paper7.QuantumMeasuredGridRun
import Paper7.QuantumRawEdgePort

/-! Serialize an original edge in either measured layer. The physical
search reads the real relocated rank/mark bank. Each compact word
uses the actual size of its own side of the doubled network. -/
noncomputable section
namespace Paper7.QuantumDoubledStream
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumEndpointFile QuantumEndpointScan QuantumDoubledNames QuantumRawEdgeRows
open QuantumMeasuredFlags QuantumRawEdgePort NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativeBinary
def layer (s:Bool) (v a:Term k):Term k:=if s then v.plus a else a
def Vleft (v f:Term k):Term k:=(v.plus v).plus f
def Vright (v:Term k):Term k:=v.plus v
def write_ (v f x y:Term k):Plan k:=.seq (field (Vleft v f) x) (.seq (field (Vright v) y) (literal [false,false]))
def port (T l n g f r:Term k) (b s out:Bool):Plan k:=
  let v:=vertices g n
  select_ (QuantumShiftedTests.lift_ T.up (find_ l.up n.up g.up r.up index s out))
    (write_ v.up f.up (layer b v.up (source_ r.up)) (layer b v.up index))
theorem layer_ (s:Bool) (v a:Term k) (u:Fin k→ℕ):(layer s v a).eval u=offset s (v.eval u)+a.eval u:=by
  cases s <;>simp [layer,offset,Term.plus,Term.eval,Bin.eval]
theorem written (v f x y:Term k) (u:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ):
    let N:=v.eval u;let K:=f.eval u;let left:=N+N+K;let right:=N+N
    left<U→x.eval u<left→y.eval u<right→text_ U m C (write_ v f x y) u=QuantumDoubledNames.fields left right (x.eval u) (y.eval u):=by
  intro N K left right cap x_ y_
  have a:(Vleft v f).eval u=left:=rfl
  have b:(Vright v).eval u=right:=rfl
  have digit (v x:Term k) (fit:x.eval u<v.eval u) (room:v.eval u<U):
      text_ U m C (field v x) u=CircuitEncoding.Code.field (v.eval u).size (x.eval u):=by
    exact (QuantumEndpointDigits.binary (inc v) x u m U C (by change x.eval u<v.eval u+1;omega) room).trans (congrArg (fun w=>CircuitEncoding.Code.field w (x.eval u)) (bits_ _))
  rw [write_,text_,text_,literal_,digit _ _ (a ▸ x_) (a ▸ cap),digit _ _ (b ▸ y_) (by change N+N<U;change N+N+K<U at cap;omega),a,b]
  rfl
theorem printed {gs:List (Gate n)} {J:Finset (Fin n)} (T l N G f R:Term k) (b s out:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (U C B:ℕ)
    (checked:Checked gs J (l.eval v) (T.eval v) B C m) (r:Fin (stages gs))
    (n_:N.eval v=n) (g_:G.eval v=stages gs) (open_:f.eval v=opens gs J) (r_:R.eval v=r.val)
    (cap:nodes gs+nodes gs+opens gs J<U) (x z:Basis n):
    text_ U m C (port T l N G f R b s out) v=entry gs x z J (offset b (base gs)+(edge gs r s out).val):=by
  let j:=edge gs r s out;let d:=(endpoint gs x z false j).val;let a:=extend v d;let V:=nodes gs;let K:=opens gs J;let size:=vertices G N
  have limit: T.eval v≤C:=checked.before.trans ((Nat.le_add_right ..).trans checked.budget)
  have ulim:V+V+K<U:=cap
  have de:d<V:=((endpoint gs x z false j).isLt).trans_eq (QuantumRawEdgeRows.count_ gs x z)
  have se:3*r.val+2<V:=by have h:=r.isLt;change _<3*stages gs+n;omega
  have left_: (endpoint gs x z true j).val=3*r.val+2:=((endpoint_iff gs x z r true s out _).mp rfl).symm
  have V_:size.eval v=V:=by simp only [size,vertices,triple,Term.plus,Term.times_value,Term.eval,Bin.eval,n_,g_,V,nodes]
  have A:(source_ R.up).eval a=3*r.val+2:=by simp only [source_,triple,Term.plus,Term.times_value,Term.eval,Bin.eval,a,Term.lifted,r_]
  have S:size.up.eval a=V:=(Term.lifted ..).trans V_;have F:f.up.eval a=K:=(Term.lifted ..).trans open_;have D:index.eval a=d:=index_value ..
  rw [port,selected_ _ _ _ _ _ d _ (by omega) (by
    intro c _;let z':=extend v c
    have help:T.up.eval z'+(C-T.eval v)=C:=by rw [Term.lifted];omega
    rw [←help,QuantumShiftedTests.interpreted]
    have data_:Ready gs (l.up.eval z') (C-T.eval v) (QuantumShiftedTests.memory m (T.up.eval z')):=by simpa only [z',Term.lifted] using checked.graph
    simpa only [z',index_value] using find_ok l.up N.up G.up R.up index s out z' _ (C-T.eval v) data_ r ((Term.lifted ..).trans n_) ((Term.lifted ..).trans g_) ((Term.lifted ..).trans r_) x z)]
  rw [actual_old,left_]
  change text_ U m C (write_ size.up f.up (layer b size.up (source_ R.up)) (layer b size.up index)) a=_
  have bounds (z:ℕ) (h:z<V):offset b V+z<V+V:=by cases b <;>simp [offset] <;>omega
  have hleft:=bounds _ se;have hright:=bounds _ de
  rw [written _ _ _ _ _ _ _ _ (by rw [S,F];exact cap) (by rw [layer_,S,F,A];omega) (by rw [layer_,S,D];exact hright),
    layer_,layer_,S,F,A,D]
#print axioms printed
end Paper7.QuantumDoubledStream
end
