import Paper7.PermissionRightDeclaredRows
import Paper7.PermissionFixedRecordCycles

/-! One immutable original pointer is decoded from all its source MSB
digits; the new name combines its owner and the actual occurrence index. -/
namespace Paper7.PermissionGeneralPhaseLiteral
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedInputFile
open PermissionExposedSourceLocation PermissionRecordChunks PermissionRecordChunkRows PermissionExposedWriting
open CircuitEncoding.Code NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter

def succ_ (x:Term d):=x.plus (.constant 1)
def piece (B N H E W a:Term d):Chunk d:=
  .pick (B.minus (.constant 1)) N (succ_ a) (succ_ W)
    (.seq (.bit a.up id) (.field W.up ((index.times (succ_ H.up)).plus (succ_ E.up))))
theorem pointer (F:CNF (Fin n)) (c:Fin F.length) (j:Fin F[c].length) (m:ℤ→Bool)
    (save:∀i<(write F).length,m i=memory (write F) i):
    view m (pos F c j.val+1) (PermissionIndexedFile.width n F.length)=field (PermissionIndexedFile.width n F.length) F[c][j].1.val:=by
  obtain ⟨a,s,split_,length⟩:=split_literal F c j
  let z:=F[c][j];let B:=PermissionIndexedFile.width n F.length
  have form:write F=(a++[z.2])++field B z.1.val++s:=by
    calc write F=a++ptr B z++s:=split_
         _=_:=by simp only [ptr,List.append_assoc,List.cons_append,List.nil_append]
  have out:=at_slice (a++[z.2]) (field B z.1.val) s
  rw [←form,field_length,List.length_append,length] at out
  have size:=PermissionExposedVariableTest.pointer_fit F c j
  apply Eq.trans _ out;apply view_congr;intro i hi;apply save;omega
theorem actual (F:CNF (Fin n)) (c:Fin F.length) (j:Fin F[c].length) (a:Layout d)
    (H E W src:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (ready:Ready F a v m)
    (mass:H.eval v=total F) (ordinal:E.eval v=(numbering F ⟨c,j⟩).val) (loc:src.eval v=pos F c j.val)
    (fits:n*(total F+1)≤2^W.eval v):
    Spells m (a.end_.eval v) (piece a.ptr a.vars H E W src) v
      (F[c][j].2::field (W.eval v) (F[c][j].1.val*(total F+1)+(numbering F ⟨c,j⟩).val+1)):=by
  let B:=PermissionIndexedFile.width n F.length;let e:=numbering F ⟨c,j⟩;let u:=F[c][j].1.val
  have old:n+F.length+1≤2^B:=Nat.le_pow_clog (by decide) _
  have posB:0<B:=by
    by_contra! zero
    have z:B=0:=Nat.eq_zero_of_le_zero zero
    rw [z,pow_zero] at old
    have:=c.isLt;omega
  have bval:(a.ptr.minus (.constant 1)).eval v+1=B:=by change a.ptr.eval v-1+1=_;rw [ready.ptr];omega
  have end_: (write F).length≤a.end_.eval v:=by have cap:=ready.cursors;rw [ready.len] at cap;omega
  have within:=PermissionExposedVariableTest.pointer_fit F c j
  have uLt:u<n:=F[c][j].1.isLt;have eLt:e.val<total F:=e.isLt
  have name_:u*(total F+1)+e.val+1<2^W.eval v:=by
    have upper:=(Nat.mul_le_mul_right (total F+1) uLt).trans fits;rw [Nat.succ_mul] at upper;omega
  let z:=extend v u
  have srcSign:m (src.eval v)=F[c][j].2:=by rw [loc,←ready.known.1 _ (by omega)];exact sign_bit F c j
  have got:=pointer F c j m (fun i hi=>(ready.known.1 i hi).symm)
  have addressValue : ((index.times (succ_ H.up)).plus (succ_ E.up)).eval z=u*(total F+1)+e.val+1:=by
    change (index.times (succ_ H.up)).eval z+(E.up.eval z+1)=_
    rw [Term.times_value,show index.eval z=u from index_value ..]
    change u*(H.up.eval z+1)+(E.up.eval z+1)=_
    rw [Term.lifted,Term.lifted,mass,ordinal,Nat.add_assoc]
  apply Spells.pick (x:=u)
  · rw [bval,show (succ_ src).eval v=pos F c j.val+1 from congrArg (·+1) loc];exact within.trans end_
  · rw [bval,ready.vars];omega
  · rw [ready.vars];exact uLt
  · rw [bval,show (succ_ src).eval v=pos F c j.val+1 from congrArg (·+1) loc];exact got
  · have out:=Spells.bit (raw:=m) (N:=a.end_.eval v) src.up id z (by rw [Term.lifted,loc];omega)
    rw [Term.lifted,srcSign] at out
    have digs:=Spells.field (raw:=m) (N:=a.end_.eval v) W.up ((index.times (succ_ H.up)).plus (succ_ E.up)) z (by rw [addressValue,Term.lifted];exact name_)
    rw [addressValue,Term.lifted] at digs;exact .seq out digs
  · simp only [List.length_cons,field_length];rfl
#print axioms actual
end Paper7.PermissionGeneralPhaseLiteral

