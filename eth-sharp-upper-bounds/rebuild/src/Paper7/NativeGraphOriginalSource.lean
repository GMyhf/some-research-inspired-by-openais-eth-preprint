import Paper7.NativePhysicalEdgeScan
import Paper7.NativeGraphResolvedSamples

/-! The bare bipartite source names the two actual endpoint vertices,
independently of packet labels. Every pointer is compact big endian;
the two original port bits follow it in the same chronological row. -/
namespace Paper7.NativeGraphTrial
open NativePhysicalSlots NativePhysicalSlots.File NativeGraphLabels NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
variable {E V B:ℕ}

def endpoints (x:Fin E→Fin V) (y:Fin E→Fin B):Locations B.size V E:=
  fun i=>(x i,⟨(y i).val,(y i).isLt.trans (Nat.size_le.mp le_rfl)⟩)
def rawEdges (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool):List Bool:=geometry (endpoints x y) Y X

theorem raw_size (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool):(rawEdges x y Y X).length=E*(V.size+B.size+2):=graph_length ..

def readsID (r:Bool) (powers lim src vw cw e q:Term k):Rel k:=
  let at_:=edgeStart src vw cw e
  numeral powers lim (if r then at_.plus vw else at_) (if r then cw else vw) q

theorem bare_id (r:Bool) (powers lim src vw cw e q:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (i:Fin E)
    (grid:Powers m (powers.eval v) (lim.eval v) cap) (widths:vw.eval v=V.size ∧ cw.eval v=B.size)
    (edge:e.eval v=i.val) (name:q.eval v<(if r then B else V))
    (budget:max (max V B) (max V.size B.size)≤lim.eval v)
    (space:src.eval v+(rawEdges x y Y X).length≤cap)
    (source:view m (src.eval v) (rawEdges x y Y X).length=rawEdges x y Y X):
    (readsID r powers lim src vw cw e q).holds v m cap↔q.eval v=(if r then ids y else ids x) i.val:=by
  let dst:=edgeStart src vw cw e;let a:=src.eval v+(V.size+B.size+2)*i.val
  have pos:dst.eval v=a:=by
    simp only [dst,a,edgeStart,Term.plus,Term.times_value,Term.eval,Bin.eval,widths.1,widths.2,edge]
  have sz:src.eval v+E*(V.size+B.size+2)≤cap:=by rwa [←raw_size x y Y X] 
  have valid:a+V.size+B.size+2≤cap:=by
    have h:=Nat.mul_le_mul_left (V.size+B.size+2) i.isLt;rw [Nat.mul_succ,Nat.mul_comm _ E] at h;unfold a;omega
  have fields:=edge_fields (endpoints x y) Y X m (src.eval v) source i
  have at__:((dst.plus vw).eval v)=a+V.size:=by change dst.eval v+vw.eval v=_;rw [pos,widths.1]
  have vp:V≤lim.eval v:=(le_max_left ..).trans ((le_max_left ..).trans budget)
  have bp:B≤lim.eval v:=(le_max_right ..).trans ((le_max_left ..).trans budget)
  have vh:V.size≤lim.eval v:=(le_max_left ..).trans ((le_max_right ..).trans budget)
  have bh:B.size≤lim.eval v:=(le_max_right ..).trans ((le_max_right ..).trans budget)
  cases r with
  | false=>
    change q.eval v<V at name
    change (numeral powers lim dst vw q).holds v m cap↔q.eval v=ids x i.val
    rw [original_id]
    exact (checked powers lim dst vw q v m cap (x i).val grid (by rwa [widths.1]) (name.le.trans vp)
      (by rw [pos,widths.1];omega) (by rw [widths.1];exact (x i).isLt.trans (Nat.size_le.mp le_rfl))
      (by rw [widths.1];exact name.trans (Nat.size_le.mp le_rfl)) (by rw [pos,widths.1];exact fields.1)).trans eq_comm
  | true=>
    change q.eval v<B at name
    change (numeral powers lim (dst.plus vw) cw q).holds v m cap↔q.eval v=ids y i.val
    rw [original_id]
    exact (checked powers lim (dst.plus vw) cw q v m cap (y i).val grid (by rwa [widths.2]) (name.le.trans bp)
      (by rw [at__,widths.2];omega) (by rw [widths.2];exact (y i).isLt.trans (Nat.size_le.mp le_rfl))
      (by rw [widths.2];exact name.trans (Nat.size_le.mp le_rfl)) (by rw [at__,widths.2];exact fields.2.1)).trans eq_comm

end Paper7.NativeGraphTrial
#print axioms Paper7.NativeGraphTrial.bare_id
