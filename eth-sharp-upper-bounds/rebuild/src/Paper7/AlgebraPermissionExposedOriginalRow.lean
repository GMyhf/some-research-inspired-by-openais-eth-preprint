import Paper7.AlgebraPermissionExposedWritePositions
import Paper7.AlgebraPermissionExposedRowLocation

/-! The old clause is printed in its original order. Its sign comes
from the actual source byte. A chain of zero length keeps the compact
owner; a nonempty chain selects its final private variable. -/
set_option maxHeartbeats 700000
namespace Paper7.PermissionExposedOriginalRow
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedUsed PermissionExposedCompactRank
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedCompactOwner PermissionExposedSubdivisionBytes
  PermissionExposedLinkBlocks PermissionExposedWriteLoop PermissionExposedInputFile
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitEncoding.Code
open scoped Classical

noncomputable def one {n:ℕ} (F:CNF (Fin n)) (r:Fin F.length) (k w j:ℕ):List Bool:=
  if h:j<F[r].length then
    let e:Position F:=⟨r,⟨j,h⟩⟩
    let i:=numbering F e
    literal_ w (last_ (Fintype.card (Used F)) (which F i) i.val k) F[r][j].2
  else literal_ w 0 false
theorem one_length {n:ℕ} (F:CNF (Fin n)) (r:Fin F.length) (k w j:ℕ):(one F r k w j).length=w+1:=by
  unfold one;split <;> simp only [literal_,List.length_cons,field_length]

noncomputable def singleRow {n:ℕ} (F:CNF (Fin n)) (r:Fin F.length) (k w:ℕ):List Bool:=
  unary_ F[r].length++tape (one F r k w) F[r].length
theorem row_length {n:ℕ} (F:CNF (Fin n)) (r:Fin F.length) (k w:ℕ):
    (singleRow F r k w).length=1+F[r].length*(w+2):=by
  have mul_:=PermissionExposedRecordScan.tlen (one F r k w) F[r].length (w+1) (fun j _=>one_length ..)
  simp only [singleRow,unary_,List.length_append,List.length_replicate,List.length_cons,List.length_nil,mul_];ring

def succ_ (a:Term d):=a.plus (.constant 1)
def address (base r j B:Term d):=advance (succ_ (base.plus r)) j (succ_ B)
theorem address_ (base r j B:Term d) (v:Fin d→ℕ):
    (address base r j B).eval v=base.eval v+r.eval v+1+j.eval v*(B.eval v+1):=by
  simp only [address,advance_eval,succ_,Term.plus,Term.eval,Bin.eval]

def literals (a:Layout d) (V e k r s w dst cap:Term d):Family d:=
  .each r (PermissionExposedDepthLiteral.family a.up V.up (e.up.plus (idx d)) k.up k.up w.up
    (address s.up r.up (idx d) a.ptr.up) (address dst.up r.up (idx d) w.up) cap.up id)
def program (a:Layout d) (V e k r s w dst cap:Term d):Family d:=
  .seq (PermissionExposedRecordWriter.unary r dst) (literals a V e k r s w dst cap)

theorem literal_bytes {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d)
    (V e k r s w dst cap:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool) (h:Ready F a v raw) (c:Fin F.length)
    (used:V.eval v=Fintype.card (Used F)) (prefix_:e.eval v=total (F.take c.val)) (rr:r.eval v=F[c].length)
    (ss:s.eval v=start F c.val) (bits:V.eval v+k.eval v*total F≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+1+r.eval v*(w.eval v+2)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v+r.eval v+1) (tape (one F c (k.eval v) (w.eval v)) (r.eval v)) raw
      (rows 0 raw ((literals a V e k r s w dst cap).rows v)):=by
  let b:=one F c (k.eval v) (w.eval v);let p:=dst.eval v+r.eval v+1
  have len (j:ℕ):(tape b j).length=j*(w.eval v+1):=PermissionExposedRecordScan.tlen b j _ (fun _ _=>one_length ..)
  have fits:p+r.eval v*(w.eval v+1)≤cap.eval v:=by
    change dst.eval v+r.eval v+1+_≤_;convert room using 1;ring
  apply PermissionExposedWriteLoop.printed _ _ v raw (a.end_.eval v) p _ b (by dsimp only [p];omega) (by rw [len];exact fits)
  intro j hj mem save
  let z:=extend v j
  have lv (c:Term d):c.up.eval z=c.eval v:=Term.lifted ..
  have ix:(idx d).eval z=j:=idx_eval ..
  let J:Fin F[c].length:=⟨j,hj.trans_eq rr⟩
  let i:=numbering F ⟨c,J⟩
  have ordinal:i.val=e.eval v+j:=by rw [prefix_];exact PermissionExposedSourceOrdinal.position F ⟨c,J⟩
  have out_: (address dst.up r.up (idx d) w.up).eval z=p+j*(w.eval v+1):=by rw [address_,lv,lv,ix,lv]
  have input_: (address s.up r.up (idx d) a.ptr.up).eval z=pos F c j:=by rw [address_,lv,lv,ix,lv,rr,ss,h.ptr];rfl
  have id_: (e.up.plus (idx d)).eval z=i.val:=by change e.up.eval z+(idx d).eval z=_;rw [lv,ix,ordinal]
  have bound:=PermissionExposedVariableTest.pointer_fit F c J
  have pos_:(pos F c j)<a.end_.eval v:=by
    have low:=h.cursors;rw [h.len] at low;change pos F c j+1+_≤_ at bound;omega
  have sign_:mem ((address s.up r.up (idx d) a.ptr.up).eval z)=F[c][j].2:=by
    rw [input_,save _ pos_,←h.known.1 _ (by change pos F c j+1+_≤_ at bound;omega)]
    exact sign_bit F c J
  have hi:p+(j+1)*(w.eval v+1)≤cap.eval v:=(Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) p).trans fits
  have result_:=PermissionExposedDepthLiteral.written F three a.up V.up (e.up.plus (idx d)) k.up k.up w.up
    (address s.up r.up (idx d) a.ptr.up) (address dst.up r.up (idx d) w.up) cap.up id z mem (lift (retained h save) j) i
    ((lv _).trans used) id_ le_rfl (by rw [lv,lv,lv];exact bits) (by rw [out_];change a.end_.up.eval z≤_;rw [lv];dsimp [p];omega)
    (by rw [out_,lv,lv];rw [Nat.succ_mul] at hi;omega)
  rw [len]
  have hj_:j<F[c].length:=hj.trans_eq rr
  simp only [b,one,dif_pos hj_,literal_,last_,PermissionExposedDepthLiteral.pointer,lv,out_,sign_,id_eq,used] at result_ ⊢
  exact result_

theorem printed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d)
    (V e k r s w dst cap:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool) (h:Ready F a v raw) (c:Fin F.length)
    (used:V.eval v=Fintype.card (Used F)) (prefix_:e.eval v=total (F.take c.val)) (rr:r.eval v=F[c].length)
    (ss:s.eval v=start F c.val) (bits:V.eval v+k.eval v*total F≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+1+r.eval v*(w.eval v+2)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (singleRow F c (k.eval v) (w.eval v)) raw
      (rows 0 raw ((program a V e k r s w dst cap).rows v)):=by
  let u:=unary_ F[c].length;let mid:=rows 0 raw ((PermissionExposedRecordWriter.unary r dst).rows v)
  have ul:u.length=r.eval v+1:=by simp [u,unary_,rr]
  have fit:dst.eval v+r.eval v+1≤cap.eval v:=by
    have extra:=Nat.mul_le_mul_left (r.eval v) (show 1≤w.eval v+2 by omega);rw [Nat.mul_one] at extra;omega
  have head:=PermissionExposedRecordWriter.unary_bytes r dst v raw (cap.eval v) (by omega)
  have hx:Writes (cap.eval v) (dst.eval v) u raw mid:=by change Writes _ _ (unary_ _) _ _ at head;rwa [rr] at head
  have keep:=retained h (fun i hi=>hx.2 i (by omega) (Or.inl (hi.trans_le space)))
  have tail_:=literal_bytes F three a V e k r s w dst cap v mid keep c used prefix_ rr ss bits space room
  apply PermissionExposedWriting.append _ _ u _ raw mid _ (by rw [ul];omega) hx
  simpa only [ul,rr,Nat.add_assoc,program,Family.rows,rows_append,mid] using tail_

#print axioms printed
end Paper7.PermissionExposedOriginalRow
