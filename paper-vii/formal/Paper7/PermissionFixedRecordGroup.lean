import Paper7.PermissionFixedRecordGate
import Paper7.PermissionFixedRecordCycles

/-! Four real truth rows are emitted at distinct chronological phases
after selecting the source record's original operand fields and tag. -/
namespace Paper7.PermissionFixedRecordGroup
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionRecordChunks PermissionFixedRecordGate PermissionRecordChunkRows PermissionFixedPhaseBytes
open PermissionFixedGateNumbers CircuitLanguages.Preparation ExplicitGate NativeBinary
def four (B H w i X Y phase base t:Term d):Chunk d:=
  .seq (.seq (.seq (one B H w i X Y phase base t false false)
    (one B H w i X Y (phase.plus (.constant 3)) base t false true))
    (one B H w i X Y (phase.plus (.constant 6)) base t true false))
    (one B H w i X Y (phase.plus (.constant 9)) base t true true)
def size_ (B:Term d):=(Term.constant 4).times ((Term.constant 1).plus ((Term.constant 3).times (B.plus (.constant 2))))
theorem body_size (w i h e b:ℕ) (o:Record):
    (rows_ b (stamp h e (group_ w i o))).length=4*(1+3*(b+2)):=by
  simp only [rows_,group_,pairs,List.map_cons,List.map_nil,stamp,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.length_append,PermissionFixedRecordCycles.row_length,label,List.length_ofFn];omega
theorem assembled (B H w i X Y phase base t:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (N:ℕ) (o:Record)
    (fields:X.eval v=o.x ∧ Y.eval v=o.y ∧ t.eval v=tag o) (access:base.eval v+6≤N)
    (raw:∀j:Fin 4,m (base.eval v+2+j.val:ℕ)=value_ o j)
    (fits:∀u∈[path (w.eval v) (i.eval v) o.x,path (w.eval v) (i.eval v) o.y,w.eval v+i.eval v],
      u*(H.eval v+1)+phase.eval v+12<2^B.eval v):
    Spells m N (four B H w i X Y phase base t) v (rows_ (B.eval v) (stamp (H.eval v) (phase.eval v) (group_ (w.eval v) (i.eval v) o))):=by
  have here:=one_row B H w i X Y phase base t false false v m N o fields access raw (fun u hu=>by have:=fits u hu;omega)
  have at_ (x y:Bool) (j:ℕ) (hj:j≤9):=one_row B H w i X Y (phase.plus (.constant j)) base t x y v m N o fields access raw
    (fun u hu=>by have:=fits u hu;change u*_+(phase.eval v+j)+3<_ ;omega)
  have full:=Spells.seq (Spells.seq (Spells.seq here (at_ false true 3 (by decide))) (at_ true false 6 (by decide))) (at_ true true 9 (by decide))
  simpa only [four,rows_,stamp,group_,pairs,names_,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_cons,List.length_nil,Term.plus,Term.eval,Bin.eval,Nat.add_assoc,List.append_assoc] using full
#print axioms assembled
end Paper7.PermissionFixedRecordGroup
