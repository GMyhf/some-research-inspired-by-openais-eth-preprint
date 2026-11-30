import Paper7.AlgebraPermissionExposedCoreSerializer
import Paper7.AlgebraPermissionExposedPositiveSerializer

/-! The complete signed file consists of its actual self-delimiting
header, the ordered core, and consecutive positive singleton fillers.
One ordinary row program writes all three regions. -/
set_option maxHeartbeats 800000
namespace Paper7.PermissionExposedSignedSerializer
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedTrimmedRecords PermissionExposedPathLetters
  PermissionExposedOrderedBytes PermissionExposedNamedFile PermissionExposedInputFile
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Classical
def coreVars (V H k:Term d):=V.plus (H.times k)
def afterHead (dst w:Term d):=(dst.plus ((Term.constant 3).times w)).plus (.constant 1)
def coreSize (m H k w:Term d):=(m.plus (H.times (w.plus (.constant 2)))).plus (H.times (k.times (PermissionExposedLinkBlocks.stride w)))
def afterCore (m H k w dst:Term d):=(afterHead dst w).plus (coreSize m H k w)
def program (a:Layout d) (V H x y z u w dst cap:Term d):Family d:=
  let k:=lengthT x y z;let s:=coreVars V H k;let r:=coreVars a.rows_ H k
  .seq (.seq (PermissionExposedRecordWriter.header w (s.plus u) (r.plus u) dst cap)
    (PermissionExposedCoreSerializer.program a V H x y z w (afterHead dst w) cap))
    (PermissionExposedPositiveSerializer.family w s u (afterCore a.rows_ H k w dst) cap)

variable {n:ℕ} (F:CNF (Fin n))
noncomputable def target (x y z u:ℕ):=padded (formula F x y z) u
noncomputable def namesCount (F:CNF (Fin n)) (k:ℕ):ℕ:=Fintype.card (Used F)+total (trimmed F)*k
theorem declarations (x y z u:ℕ):(target F x y z u).length=F.length+total F*length x y z+u:=by
  rw [target,(PermissionExposedNamedFile.size _ _).1,formula,code_len,PermissionExposedUsed.length_,ports]
theorem file (x y z u w:ℕ)
    (ww:w=PermissionIndexedFile.width (namesCount F (length x y z)+u) (target F x y z u).length):
    PermissionIndexedFile.write (target F x y z u)=
      header (namesCount F (length x y z)+u) (target F x y z u).length w++
        clauses w (formula F x y z)++clauses w (tail_ (namesCount F (length x y z)) u):=by
  have form:PermissionIndexedFile.write (target F x y z u)=
      header (namesCount F (length x y z)+u) (target F x y z u).length w++clauses w (target F x y z u):=by
    rw [ww];rfl
  rw [form,target,pad_bytes,List.append_assoc]
  rfl

theorem printed (three:∀C∈F,C.length≤3) (a:Layout d) (V H x y z u w dst cap:Term d) (v:Fin d→ℕ)
    (m:ℤ→Bool) (h:Ready F a v m) (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F)
    (ww:w.eval v=PermissionIndexedFile.width (namesCount F ((lengthT x y z).eval v)+u.eval v)
      (target F (x.eval v) (y.eval v) (z.eval v) (u.eval v)).length)
    (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+(PermissionIndexedFile.write (target F (x.eval v) (y.eval v) (z.eval v) (u.eval v))).length≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionIndexedFile.write (target F (x.eval v) (y.eval v) (z.eval v) (u.eval v))) m
      (rows 0 m ((program a V H x y z u w dst cap).rows v)):=by
  let k:=lengthT x y z;let s:=coreVars V H k;let r:=coreVars a.rows_ H k;let old:=formula F (x.eval v) (y.eval v) (z.eval v)
  let X:=namesCount F (k.eval v);let Q:=target F (x.eval v) (y.eval v) (z.eval v) (u.eval v)
  let hd:=header (X+u.eval v) Q.length (w.eval v);let cs:=clauses (w.eval v) old
  let fs:=clauses (w.eval v) (tail_ X (u.eval v))
  have ks:k.eval v=length (x.eval v) (y.eval v) (z.eval v):=len_eval ..
  have ff:PermissionIndexedFile.write Q=hd++cs++fs:=by
    change PermissionIndexedFile.write Q=header (namesCount F (k.eval v)+u.eval v) _ _++_++clauses _ (tail_ (namesCount F (k.eval v)) _)
    rw [ks]
    apply file
    exact ww.trans (congrArg (fun j=>PermissionIndexedFile.width (namesCount F j+u.eval v) Q.length) ks)
  have rv:(r.plus u).eval v=Q.length:=by
    change a.rows_.eval v+(H.times k).eval v+u.eval v=_
    rw [Term.times_value,h.rows_,occ,ks];exact (declarations ..).symm
  have sv:s.eval v=X:=by
    change V.eval v+(H.times k).eval v=_
    rw [Term.times_value,used,occ]
    change _=Fintype.card (Used F)+total (trimmed F)*(k.eval v)
    rw [ports]
  have nv:(s.plus u).eval v=X+u.eval v:=congrArg (·+u.eval v) sv
  have bounds:X+u.eval v+Q.length+1≤2^w.eval v:=by rw [ww];exact Nat.le_pow_clog (by decide) _
  have hl:hd.length=3*w.eval v+1:=header_len .. 
  have cl:cs.length=F.length+total F*(w.eval v+2)+total F*(k.eval v*(2*w.eval v+5)):=by rw [ks];exact PermissionExposedCoreSerializer.size_ ..
  have fl:fs.length=u.eval v*(w.eval v+3):=by unfold fs;rw [PermissionExposedPositiveSerializer.bytes,PermissionExposedPositiveSerializer.distance]
  have full:dst.eval v+(hd.length+cs.length+fs.length)≤cap.eval v:=by
    change dst.eval v+(PermissionIndexedFile.write Q).length≤_ at room
    simpa only [ff,List.length_append] using room
  let A:=PermissionExposedRecordWriter.header w (s.plus u) (r.plus u) dst cap
  let B:=PermissionExposedCoreSerializer.program a V H x y z w (afterHead dst w) cap
  let mid:=rows 0 m (A.rows v);let out:=rows 0 mid (B.rows v)
  have one:=PermissionExposedRecordWriter.header_bytes w (s.plus u) (r.plus u) dst cap v m (by omega) (nv ▸ (by omega))
    (rv ▸ (by omega))
  rw [nv,rv] at one
  have first:Writes (cap.eval v) (dst.eval v) hd m mid:=one
  have keep:=retained h (fun j hj=>first.2 j (by omega) (Or.inl (hj.trans_le space)))
  have begin_:(afterHead dst w).eval v=dst.eval v+hd.length:=by rw [hl];change dst.eval v+((Term.constant 3).times w).eval v+1=_;rw [Term.times_value];change dst.eval v+3*w.eval v+1=_;omega
  have size_:(coreSize a.rows_ H k w).eval v=cs.length:=by
    simp only [coreSize,Term.plus,Term.times_value,Term.eval,Bin.eval,PermissionExposedLinkBlocks.stride_eval,h.rows_,occ,cl]
  have end_:(afterCore a.rows_ H k w dst).eval v=dst.eval v+(hd++cs).length:=by
    change (afterHead dst w).eval v+(coreSize a.rows_ H k w).eval v=_;rw [size_,begin_,List.length_append];omega
  have eqX:X=Fintype.card (Used F)+total F*k.eval v:=by unfold X namesCount;rw [ports]
  have two:=PermissionExposedCoreSerializer.printed F three a V H x y z w (afterHead dst w) cap v mid keep used occ
    (by rw [used];change Fintype.card (Used F)+k.eval v*total F≤_;rw [Nat.mul_comm];omega)
    (by rw [begin_];omega) (by rw [begin_];change dst.eval v+hd.length+F.length+total F*(w.eval v+2)+total F*(k.eval v*(2*w.eval v+5))≤_;omega)
  rw [begin_] at two
  have middle:=PermissionExposedWriting.append (cap.eval v) (dst.eval v) hd cs m mid out (by omega) first two
  have last:=PermissionExposedPositiveSerializer.printed w s u (afterCore a.rows_ H k w dst) cap v out
    (by rw [end_,List.length_append,←fl];omega) (by rw [sv];omega)
  rw [end_,sv] at last
  rw [ff]
  apply PermissionExposedWriting.append _ _ (hd++cs) fs m out _ (by rw [List.length_append];omega) middle
  simpa only [program,Family.rows,rows_append,A,B,mid,out,k,s,r] using last

#print axioms printed
end Paper7.PermissionExposedSignedSerializer
