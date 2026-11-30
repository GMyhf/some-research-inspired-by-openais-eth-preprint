import Paper7.AlgebraPermissionRightOldRows
import Paper7.AlgebraPermissionRightNegativeRows
import Paper7.AlgebraPermissionExposedSignedSerializer

/-! An actual canonical indexed formula, including its new true header,
all widened original literals, and all signed negative fillers. -/
namespace Paper7.PermissionRightPadSerializer
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedInputFile PermissionExposedWriting
  PermissionExposedSourceLocation WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Classical
def afterHead (dst w:Term d):=(dst.plus ((Term.constant 3).times w)).plus (.constant 1)
def afterOld (dst w m H:Term d):=((afterHead dst w).plus m).plus (H.times (w.plus (.constant 2)))
def size_ (w m H u:Term d):=
  ((((Term.constant 3).times w).plus (.constant 1)).plus m).plus
    ((H.times (w.plus (.constant 2))).plus (u.times (w.plus (.constant 3))))
def program (a:Layout d) (V H U w dst cap:Term d):Family d:=
  .seq (.seq (PermissionExposedRecordWriter.header w (V.plus U) (a.rows_.plus U) dst cap)
    (PermissionExposedOriginalRows.program a V H (.constant 0) w (afterHead dst w) cap))
    (PermissionRightNegativeRows.family w V U (afterOld dst w a.rows_ H) cap)

variable {n:ℕ} (F:CNF (Fin n))
theorem file (u w:ℕ) (width_:w=width (n+u) (F.length+u)):
    write (PermissionRightNegativeRows.padded F u)=
      header (n+u) (F.length+u) w++clauses w F++clauses w (PermissionRightNegativeRows.tail_ n u):=by
  let Q:=PermissionRightNegativeRows.padded F u
  have dl:Q.length=F.length+u:=(PermissionRightNegativeRows.size F u).1
  have ff:write Q=header (n+u) Q.length (width (n+u) Q.length)++clauses (width (n+u) Q.length) Q:=rfl
  rw [dl,←width_] at ff
  rw [ff,PermissionRightNegativeRows.pieces,List.append_assoc]
theorem length_ (u w:ℕ) (width_:w=width (n+u) (F.length+u)):
    (write (PermissionRightNegativeRows.padded F u)).length=3*w+1+F.length+total F*(w+2)+u*(w+3):=by
  rw [file F u w width_,List.length_append,List.length_append,header_len,clause_length,
    PermissionRightNegativeRows.bytes,PermissionRightNegativeRows.distance]
  change _+(F.length+total F*(w+2))+_=_
  omega

theorem printed (used:Function.Surjective (owner F)) (three:∀C∈F,C.length≤3)
    (a:Layout d) (V H U w dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (ready:Ready F a v m)
    (dims:V.eval v=n ∧ H.eval v=total F) (ww:w.eval v=width (n+U.eval v) (F.length+U.eval v))
    (space:a.end_.eval v≤dst.eval v) (room:dst.eval v+(size_ w a.rows_ H U).eval v≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (write (PermissionRightNegativeRows.padded F (U.eval v))) m
      (rows 0 m ((program a V H U w dst cap).rows v)):=by
  let u:=U.eval v;let k:=w.eval v;let dest:=dst.eval v
  let hd:=header (n+u) (F.length+u) k;let cs:=clauses k F
  let fs:=clauses k (PermissionRightNegativeRows.tail_ n u)
  have hl:hd.length=3*k+1:=header_len ..
  have cl:cs.length=F.length+total F*(k+2):=clause_length ..
  have fl:fs.length=u*(k+3):=by unfold fs;rw [PermissionRightNegativeRows.bytes,PermissionRightNegativeRows.distance]
  have cost:(size_ w a.rows_ H U).eval v=hd.length+cs.length+fs.length:=by
    rw [hl,cl,fl];simp only [size_,Term.plus,Term.times_value,Term.eval,Bin.eval,ready.rows_,dims.2,k,u];omega
  rw [cost] at room
  have bounds:n+u+(F.length+u)+1≤2^k:=by
    change n+U.eval v+(F.length+U.eval v)+1≤2^w.eval v
    rw [ww];exact Nat.le_pow_clog (by decide) _
  have nval:(V.plus U).eval v=n+u:=congrArg (·+u) dims.1
  have rval:(a.rows_.plus U).eval v=F.length+u:=congrArg (·+u) ready.rows_
  let A:=PermissionExposedRecordWriter.header w (V.plus U) (a.rows_.plus U) dst cap
  let B:=PermissionExposedOriginalRows.program a V H (.constant 0) w (afterHead dst w) cap
  let mid:=rows 0 m (A.rows v);let after:=rows 0 mid (B.rows v)
  have left:=PermissionExposedRecordWriter.header_bytes w (V.plus U) (a.rows_.plus U) dst cap v m (by omega)
    (by rw [nval];change n+u<2^k;omega) (by rw [rval];change F.length+u<2^k;omega)
  rw [nval,rval] at left
  have first:Writes (cap.eval v) dest hd m mid:=left
  have keep:=retained ready (fun j hj=>first.2 j (by omega) (Or.inl (hj.trans_le space)))
  have hdpos:(afterHead dst w).eval v=dest+hd.length:=by rw [hl];simp only [afterHead,Term.plus,Term.times_value,Term.eval,Bin.eval,dest,k];omega
  have endpos:(afterOld dst w a.rows_ H).eval v=dest+(hd++cs).length:=by
    change (afterHead dst w).eval v+a.rows_.eval v+(H.times (w.plus (.constant 2))).eval v=_
    rw [hdpos,ready.rows_,Term.times_value,dims.2,List.length_append,cl];change _+_+total F*(k+2)=_;omega
  have core:=PermissionRightOldRows.printed F used three a V H w (afterHead dst w) cap v mid keep dims.1 dims.2
    (by change n≤2^k;omega) (by rw [hdpos];omega) (by rw [hdpos];change dest+hd.length+F.length+total F*(k+2)≤_;omega)
  rw [hdpos] at core
  have two:=PermissionExposedWriting.append (cap.eval v) dest hd cs m mid after (by omega) first core
  have rest:=PermissionRightNegativeRows.printed w V U (afterOld dst w a.rows_ H) cap v after
    (by rw [endpos,List.length_append];change dest+(hd.length+cs.length)+u*(k+3)≤_;omega)
    (by rw [dims.1];change n+u≤2^k;omega)
  rw [endpos,dims.1] at rest
  rw [file F _ _ ww]
  apply PermissionExposedWriting.append _ _ (hd++cs) fs m after _ (by rw [List.length_append];omega) two
  simpa only [program,Family.rows,rows_append,A,B,mid,after] using rest

#print axioms printed
end Paper7.PermissionRightPadSerializer
