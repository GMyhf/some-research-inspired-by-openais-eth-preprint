import Paper7.PermissionFixedRecordGate
import Paper7.PermissionFixedRecordBytes
import Paper7.PermissionFixedRecordCycles
import Paper7.PermissionFixedPrefixPins

/-! Output and partial public pins are honest singleton clauses. Witness
coordinates are absent from this list. The real suffix supplies each sign. -/
namespace Paper7.PermissionFixedRecordPins
open DefinitionalCNF PermissionRecordChunks PermissionRecordChunkRows PermissionFixedPhaseBytes PermissionFixedRecordGate
open PermissionExposedWriteLoop NativeBinary CircuitEncoding
open CircuitLanguages.Preparation WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
def signs (bs:List Bool):CNF ℕ:=List.ofFn (fun i:Fin bs.length=>[(i.val,bs[i])])
def unit (B H x e:Term d) (sg:Chunk d):Chunk d:=clause B [(num H x e,sg)]
def unitBytes (B:Term d):=B.plus (.constant 3)
theorem emitted (B H x e:Term d) (sg:Chunk d) (v:Fin d→ℕ) (m:ℤ→Bool) (N:ℕ) (b:Bool)
    (bval:Spells m N sg v [b]) (fit:x.eval v*(H.eval v+1)+e.eval v+1<2^B.eval v):
    Spells m N (unit B H x e sg) v (row (B.eval v) (label (H.eval v) (e.eval v) [(x.eval v,b)])):=by
  change Spells _ _ (clause _ _) _ (row _ [(x.eval v*(H.eval v+1)+e.eval v+0+1,b)])
  apply written;exact .cons ⟨numerical ..,fit,bval⟩ .nil
def program (B H pre start first:Term d):Chunk d:=.each pre (unitBytes B)
  (unit B.up H.up index (first.up.plus index) (.bit (start.up.plus index) id))
theorem earlier (bs:List Bool) (k:ℕ) (hk:k≤bs.length):PermissionDiagonalOrder.total ((signs bs).take k)=k:=by
  unfold PermissionDiagonalOrder.total
  rw [List.map_take]
  have all_:(signs bs).map List.length=List.replicate bs.length 1:=by simp [signs,List.map_ofFn,Function.comp_def]
  rw [all_,List.take_replicate,List.sum_replicate_nat,Nat.min_eq_left hk,Nat.mul_one]
theorem signed (bs:List Bool) (B H e:ℕ):
    rows_ B (stamp H e (signs bs))=tape (fun j=>row B (label H (e+j) [(j,bs[j]?.getD false)])) bs.length:=by
  rw [rows_,tape,PermissionExposedOrderedBytes.tape_eq]
  have elem (i:Fin bs.length):let f:=stamp H e (signs bs)
    ∃h:i.val<f.length,f[i.val]'h=label H (e+i.val) [(i.val,bs[i.val])]:=by
    have len:i.val<(signs bs).length:=by simp [signs]
    exact ⟨len.trans_eq (stamp_len ..).symm,by rw [stamp_at H e _ ⟨i.val,len⟩,earlier bs i.val i.isLt.le];simp [signs]⟩
  have listEq:stamp H e (signs bs)=List.ofFn (fun i:Fin bs.length=>label H (e+i.val) [(i.val,bs[i.val])]):=by
    apply List.ext_getElem (by simp [stamp_len,signs]);intro i hi hj;rw [List.getElem_ofFn];exact (elem ⟨i,by simpa only [List.length_ofFn] using hj⟩).choose_spec
  rw [listEq,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten;apply congrArg List.ofFn;funext i
  simp
theorem loaded (B H pre start first:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (N:ℕ) (bs:List Bool)
    (n:pre.eval v=bs.length) (within:start.eval v+bs.length≤N)
    (source:∀j:Fin bs.length,m (start.eval v+j.val:ℕ)=bs[j])
    (cap:∀j<bs.length,j*(H.eval v+1)+(first.eval v+j)+1<2^B.eval v):
    Spells m N (program B H pre start first) v (rows_ (B.eval v) (stamp (H.eval v) (first.eval v) (signs bs))):=by
  rw [signed,←n]
  apply Spells.each
  · intro j hj
    have small:=hj.trans_eq n;let env:=extend v j
    have up (t:Term d):t.up.eval env=t.eval v:=Term.lifted ..
    have iv:(index (k:=d)).eval env=j:=index_value ..
    have pos:(start.up.plus index).eval env=start.eval v+j:=by change start.up.eval env+index.eval env=_;rw [up,iv]
    have ord:(first.up.plus index).eval env=first.eval v+j:=by change first.up.eval env+index.eval env=_;rw [up,iv]
    have bit:=Spells.bit (raw:=m) (N:=N) (start.up.plus index) id env (by rw [pos];omega)
    have eq:m ((start.up.plus index).eval env)=bs[j]?.getD false:=by rw [pos,source ⟨j,small⟩,List.getElem?_eq_getElem small];rfl
    rw [eq] at bit
    have result_:=emitted B.up H.up index (first.up.plus index) (.bit (start.up.plus index) id) env m N _ bit (by rw [iv,up,ord,up];exact cap j small)
    simpa only [up,iv,ord,id_eq] using result_
  · intro j _;rw [PermissionFixedRecordCycles.row_length];simp [label,unitBytes,Term.plus,Term.eval,Bin.eval];omega
#print axioms loaded
end Paper7.PermissionFixedRecordPins
