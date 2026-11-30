import Paper7.PermissionFixedRecordPins
import Paper7.PermissionFixedGateTableFile

/-! The last standard DAG field names the wire whose positive unit is
required. Its full original MSB word is read on the same physical tape. -/
namespace Paper7.PermissionFixedOutputField
open PermissionRecordChunks PermissionFixedPhaseBytes PermissionFixedRecordPins PermissionFixedRecordGate
open PermissionFixedGateTableFile PermissionFixedRecordBytes PermissionRecordChunkRows
open CircuitEncoding WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativeBinary
def collect (B H C G W phase:Term d):Chunk d:=
  .pick (C.minus (.constant 1)) (W.plus G) (record_ C G) (unitBytes B)
    (unit B.up H.up index phase.up (sign true))
theorem loaded (B H C G W phase:Term d) (v:Fin d→ℕ) (c:Circuit (Fin w)) (bs:List Bool)
    (dims:C.eval v=Code.width w c.gates ∧ G.eval v=c.gates ∧ W.eval v=w)
    (room:phase.eval v+1≤H.eval v) (cap:(w+c.gates)*(H.eval v+1)≤2^B.eval v):
    let xs:=input c bs
    Spells (memory xs) xs.length (collect B H C G W phase) v
      (row (B.eval v) (label (H.eval v) (phase.eval v) [(Code.address c.output,true)])):=by
  let xs:=input c bs;let a:=Code.address c.output;let cw:=Code.width w c.gates;let m:=memory xs;let V:=extend v a
  let addr:=record_ C G
  have pos:0<cw:=Nat.succ_pos _
  have av:addr.eval v=at_ cw c.gates:=by simp only [addr,record_,Term.times_value,Term.plus,Term.eval,Bin.eval,dims.1,dims.2.1];rfl
  have wv:(C.minus (.constant 1)).eval v+1=cw:=by change C.eval v-1+1=cw;rw [dims.1];omega
  have bound:w+c.gates≤2^cw:=(Nat.le_add_right (w+c.gates) 2).trans (Code.room ..).le
  have small:a<w+c.gates:=Code.address_lt _
  have bytes:=selectedOut c bs
  have source:=CircuitLanguages.Preparation.CountCompiler.GateCNF.segment_bound bytes
  rw [Code.field_length] at source
  have field_:=slice bytes;rw [Code.field_length] at field_
  have up (t:Term d):t.up.eval V=t.eval v:=Term.lifted ..
  have numer:a*(H.eval v+1)+phase.eval v+1<2^B.eval v:=by
    have rhs:=(Nat.mul_le_mul_right (H.eval v+1) small).trans cap;rw [Nat.succ_mul] at rhs
    omega
  have body:=emitted B.up H.up index phase.up (sign true) V m xs.length true (fixed ..) (by rw [show index.eval V=a from index_value ..,up,up,up];exact numer)
  simp only [up,show index.eval V=a from index_value ..] at body
  apply Spells.pick (C.minus (.constant 1)) (W.plus G) addr (unitBytes B) (unit B.up H.up index phase.up (sign true)) v a
  · change addr.eval v+_≤_;rw [av,wv];exact source
  · rw [wv];change W.eval v+G.eval v≤_;rw [dims.2.1,dims.2.2];exact bound
  · change a<W.eval v+G.eval v;rw [dims.2.1,dims.2.2];exact small
  · change view m (addr.eval v) _=_;rw [av,wv];exact field_
  · exact body
  · rw [PermissionFixedRecordCycles.row_length];simp [label,unitBytes,Term.plus,Term.eval,Bin.eval];omega
#print axioms loaded
end Paper7.PermissionFixedOutputField
