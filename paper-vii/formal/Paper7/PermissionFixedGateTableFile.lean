import Paper7.PermissionFixedRecordDecode
import Paper7.PermissionFixedGateScan

/-! Every signed three-literal truth clause is derived from the record in
the original named file, including relative predecessor reindexing. -/
namespace Paper7.PermissionFixedGateTableFile
open PermissionRecordChunks PermissionFixedPhaseBytes PermissionFixedGateNumbers PermissionFixedRecordGate
  PermissionFixedRecordGroup PermissionFixedRecordDecode PermissionFixedGateScan
open CircuitEncoding CircuitLanguages.Preparation CountCompiler.GateCNF NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
def record_ (C i:Term k):=(((Term.constant 3).times C).plus (.constant 1)).plus
    (i.times ((Term.constant 6).plus ((Term.constant 2).times C)))
def reverse_ (g j:Term k):=(g.minus (.constant 1)).minus j
def code (B H w g C:Term k):Chunk k:=
  let i:=reverse_ g.up index
  .each g (size_ B) (withX B.up H.up w.up i ((Term.constant 12).times index) (record_ C.up i) C.up (w.plus g).up)
theorem original (B H W G C:Term k) (v:Fin k→ℕ) (c:Circuit (Fin w)) (bs:List Bool) (pos:0<w)
    (dims:W.eval v=w ∧ G.eval v=c.gates ∧ C.eval v=Code.width w c.gates) (phases:12*c.gates≤H.eval v)
    (capacity:(w+c.gates)*(H.eval v+1)≤2^B.eval v):
    let xs:=PermissionFixedRecordBytes.input c bs
    Spells (memory xs) xs.length (code B H W G C) v (rows_ (B.eval v) (stamp (H.eval v) 0 (body_ w c.table 0))):=by
  let xs:=PermissionFixedRecordBytes.input c bs;let raw:=memory xs;let b:=B.eval v;let h:=H.eval v
  let g:=c.gates;let A:=Code.width w g
  rw [allGroups]
  change Spells raw xs.length _ _ (PermissionExposedWriteLoop.tape (groupAt c.table 0 b h 0) g)
  rw [←show G.eval v=g from dims.2.1]
  apply Spells.each
  · intro j hj
    have hj':j<g:=hj.trans_eq dims.2.1
    let i:=g-1-j;have hi:i<g:=by unfold i;omega
    let o:=(records c.table)[i]'(by rw [record_count];exact hi)
    let u:=extend v j;let I:=reverse_ G.up index
    have up (t:Term k):t.up.eval u=t.eval v:=Term.lifted ..
    have it:I.eval u=i:=by change G.up.eval u-1-index.eval u=_;rw [up,dims.2.1,show index.eval u=j from index_value ..]
    have base:(record_ C.up I).eval u=PermissionFixedRecordBytes.at_ A i:=by
      simp only [record_,Term.times_value,Term.plus,Term.eval,Bin.eval,up,dims.2.2,it];rfl
    have at_:=PermissionFixedRecordBytes.original c bs i hi
    have data_:=PermissionFixedRecordBytes.fields at_ (PermissionFixedRecordBytes.typed c.table o (List.getElem_mem ..))
    have ptr:=pointers_ pos c.table i hi
    have x:o.x<w+(g-1-i):=ptr.1;have y:o.y<w+(g-1-i):=ptr.2
    have cap:=Code.room w g
    have ord:((Term.constant 12).times index).eval u=12*j:=by rw [Term.times_value,index_value];rfl
    have lim:(W.plus G).up.eval u=w+g:=by rw [up];change W.eval v+G.eval v=_;rw [dims.1,dims.2.1]
    have fit (q:ℕ) (hq:q<w+g):q*(h+1)+12*j+12<2^b:=by
      have bound:=(Nat.mul_le_mul_right (h+1) hq).trans capacity;rw [Nat.succ_mul] at bound
      have upto:12*j+12≤12*g:=by omega
      have range_:12*j+12≤h:=upto.trans phases
      calc
        _=q*(h+1)+(12*j+12):=Nat.add_assoc ..
        _≤q*(h+1)+h:=Nat.add_le_add_left range_ _
        _<q*(h+1)+(h+1):=Nat.add_lt_add_left (Nat.lt_succ_self _) _
        _≤2^b:=bound
    have work:=loaded B.up H.up W.up I ((Term.constant 12).times index) (record_ C.up I) C.up (W.plus G).up u raw xs.length o
      (by rw [base,up,dims.2.2];exact data_) (by rw [up,dims.2.2];exact Nat.succ_pos _)
      (by rw [lim,up,dims.2.2];exact (Nat.le_add_right (w+g) 2).trans cap.le) (by rw [lim];constructor <;>omega)
      (by simp only [up,dims.1,it,ord];intro q hq
          rcases List.mem_cons.mp hq with rfl|mem;exact fit _ (within _ _ _ _ hi x)
          rcases List.mem_cons.mp mem with rfl|mem;exact fit _ (within _ _ _ _ hi y)
          obtain rfl:=List.mem_singleton.mp mem;exact fit _ (Nat.add_lt_add_left hi w))
    rw [groupAt,dif_pos hj'];simp only [Nat.zero_add]
    simpa only [up,dims.1,it,ord] using work
  · intro j hj
    rw [groupAt,dif_pos (hj.trans_eq dims.2.1),body_size,size_,Term.times_value];rfl
#print axioms original
end Paper7.PermissionFixedGateTableFile
