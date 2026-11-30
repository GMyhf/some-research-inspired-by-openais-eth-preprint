import Paper7.QuantumEndpointFinder
import Paper7.QuantumRawEdgeRows
import Paper7.NativePhysicalStreamMap

/-! A bounded numerical search emits one genuine D1 endpoint row
from the actual gate-source memory. No marker is dropped when its
data bit is zero. -/
noncomputable section
namespace Paper7.QuantumRawEdgePort
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointFile QuantumRawEdgeRows QuantumEndpointScan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open NativePhysicalSlots.Stream
def vertices (g n:Term k):Term k:=(triple g).plus n
def source_ (r:Term k):Term k:=(triple r).plus (.constant 2)
def field (b a:Term k):Plan k:=QuantumEndpointDigits.numeral (inc b) a
def fields (b a c:Term k):Plan k:=.seq (field b a) (.seq (field b c) (literal [false,false]))
def one (l n g r:Term k) (s out:Bool):Plan k:=
  select_ (find_ l.up n.up g.up r.up index s out) (fields (vertices g.up n.up) (source_ r.up) index)
theorem fields_ (b a c:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ) (size:b.eval v<U)
    (left:a.eval v<b.eval v) (right:c.eval v<b.eval v):
    text_ U m C (fields b a c) v=CircuitEncoding.Code.field (b.eval v).size (a.eval v)++
      (CircuitEncoding.Code.field (b.eval v).size (c.eval v)++[false,false]):=by
  have digit (d:Term k) (hd:d.eval v<b.eval v):text_ U m C (field b d) v=CircuitEncoding.Code.field (b.eval v).size (d.eval v):=by
    have h:=QuantumEndpointDigits.binary (inc b) d v m U C (by change d.eval v<b.eval v+1;omega) size
    exact h.trans (congrArg (fun w=>CircuitEncoding.Code.field w (d.eval v)) (bits_ _))
  simp only [fields,text_,digit a left,digit c right,literal_]
theorem row_ {gs:List (Gate n)} (l N G R:Term k) (s out:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (data_:Ready gs (l.eval v) C m) (r:Fin (stages gs)) (n_:N.eval v=n) (g_:G.eval v=stages gs) (r_:R.eval v=r.val)
    (cap:nodes gs<U) (x z:Basis n):
    text_ U m C (one l N G R s out) v=row gs x z (edge gs r s out).val:=by
  let j:=edge gs r s out;let dest:=(endpoint gs x z false j).val;let a:=extend v dest
  have small:dest<nodes gs:=(count_ gs x z) ▸ (endpoint gs x z false j).isLt
  have src:3*r.val+2<nodes gs:=by have h:=r.isLt;unfold nodes;omega
  have V: (vertices G.up N.up).eval a=nodes gs:=by simp only [vertices,triple,Term.plus,Term.times_value,Term.eval,Bin.eval,a,Term.lifted,n_,g_,nodes]
  have A:(source_ R.up).eval a=3*r.val+2:=by simp only [source_,triple,Term.plus,Term.times_value,Term.eval,Bin.eval,a,Term.lifted,r_]
  have D:index.eval a=dest:=index_value ..
  rw [one,selected_ _ _ _ _ _ dest _ (small.trans cap) (by
    intro c _;let b:=extend v c
    have ready:Ready gs (l.up.eval b) C m:=by simpa only [b,Term.lifted] using data_
    simpa only [b,index_value] using find_ok l.up N.up G.up R.up index s out b m C ready r
      ((Term.lifted ..).trans n_) ((Term.lifted ..).trans g_) ((Term.lifted ..).trans r_) x z)]
  rw [QuantumRawEdgeRows.word]
  change text_ U m C _ a=_
  rw [fields_ _ _ _ _ _ _ _ (by rwa [V]) (by rwa [A,V]) (by rwa [D,V]),V,A,D]
#print axioms row_
end Paper7.QuantumRawEdgePort
end
