import Paper7.PermissionRightDeclaredRows
import Paper7.AlgebraPermissionExposedAnswerPrefix

/-! A fixed source-row program prints the complete standard declared
formula with every occurring and nonoccurring variable correctly priced. -/
namespace Paper7.PermissionRightDeclaredSerializer
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
open PermissionExposedSourceLocation PermissionExposedWriting PermissionRecordChunks
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary
def oldSize (w m H:Term d):=m.plus (H.times (w.plus (.constant 2)))
def tailSize (w n:Term d):=n.times (((Term.constant 2).times w).plus (.constant 5))
def headSize (w:Term d):=((Term.constant 3).times w).plus (.constant 1)
def length_ (w m n H:Term d):=(headSize w).plus ((oldSize w m H).plus (tailSize w n))
def code (a:Layout d) (V H w dst:Term d):Family d:=
  let cap:=dst.plus (length_ w a.rows_ a.vars H);let old:=dst.plus (headSize w);let ending:=old.plus (oldSize w a.rows_ H)
  .seq (.seq (PermissionExposedRecordWriter.header w a.vars (a.rows_.plus a.vars) dst cap)
    (PermissionExposedOriginalRows.program a V H (.constant 0) w old cap))
      (render (PermissionRightDeclaredRows.chunk w a.vars) ending cap)
theorem write_ {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d)
    (V H w dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (ready:Ready F a v m) (used:V.eval v=Fintype.card (Used F))
    (mass:H.eval v=total F) (dim:w.eval v=width n (F.length+n)) (space:a.end_.eval v≤dst.eval v):
    let f:=PermissionRightDeclaredNames.target F;let len:=length_ w a.rows_ a.vars H
    (write f).length=len.eval v ∧ Writes (dst.eval v+len.eval v) (dst.eval v) (write f) m (rows 0 m ((code a V H w dst).rows v)):=by
  let b:=w.eval v;let f:=PermissionRightDeclaredNames.target F;let tmp:=rename (PermissionRightDeclaredNames.names F) F;let t:=PermissionRightDeclaredNames.tails n
  let cap:=dst.plus (length_ w a.rows_ a.vars H);let old:=dst.plus (headSize w);let ending:=old.plus (oldSize w a.rows_ H)
  let head:=PermissionExposedInputFile.header n (F.length+n) b;let middle:=clauses b tmp;let tail_:=clauses b t
  have exact_:write f=head++middle++tail_:=by
    have z:write f=PermissionExposedInputFile.header n f.length (width n f.length)++clauses (width n f.length) f:=rfl
    rw [z,PermissionRightDeclaredNames.length_,←dim,PermissionRightDeclaredRows.body,List.append_assoc]
  have hl:head.length=(headSize w).eval v:=by rw [show head.length=_ from PermissionExposedInputFile.header_len ..,headSize];simp only [Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
  have ml:middle.length=(oldSize w a.rows_ H).eval v:=by rw [show middle.length=_ from PermissionRightDeclaredRows.length_ F b];simp only [oldSize,Term.plus,Term.eval,Bin.eval,Term.times_value,ready.rows_,mass];rfl
  have tl:tail_.length=(tailSize w a.vars).eval v:=by rw [show tail_.length=_ from PermissionRightDeclaredRows.tail_length n b];simp only [tailSize,Term.plus,Term.eval,Bin.eval,Term.times_value,ready.vars];rfl
  let len:=length_ w a.rows_ a.vars H
  have l:(write f).length=len.eval v:=by rw [exact_,List.length_append,List.length_append,hl,ml,tl];change _+_+_= _+(_+_);omega
  have capValue:cap.eval v=dst.eval v+head.length+middle.length+tail_.length:=by rw [hl,ml,tl];change _+(_+(_+_))=_+_+_+_;omega
  have oa:old.eval v=dst.eval v+head.length:=congrArg (dst.eval v+·) hl.symm
  have end_:ending.eval v=dst.eval v+head.length+middle.length:=by change old.eval v+_=_;rw [oa,ml]
  have power:n+(F.length+n)+1≤2^b:=by dsimp [b];rw [dim];exact Nat.le_pow_clog (by decide) _
  let fir:=PermissionExposedRecordWriter.header w a.vars (a.rows_.plus a.vars) dst cap
  let M:=rows 0 m (fir.rows v)
  have ff:=PermissionExposedRecordWriter.header_bytes w a.vars (a.rows_.plus a.vars) dst cap v m
    (by change dst.eval v+1+3*b≤_;rw [capValue];have h:head.length=3*b+1:=PermissionExposedInputFile.header_len ..;omega)
    (by rw [ready.vars];exact (by omega:n<2^b)) (by change a.rows_.eval v+a.vars.eval v<2^b;rw [ready.rows_,ready.vars];omega)
  have first:Writes (cap.eval v) (dst.eval v) head m M:=by
    have sum:(a.rows_.plus a.vars).eval v=F.length+n:=by change _+_= _;rw [ready.rows_,ready.vars]
    simpa only [sum,ready.vars] using ff
  have safe:=PermissionExposedSourceLocation.retained ready (fun j hj=>first.2 j (by omega) (.inl (hj.trans_le space)))
  let sec:=PermissionExposedOriginalRows.program a V H (.constant 0) w old cap;let S:=rows 0 M (sec.rows v)
  have mlen:middle.length=F.length+total F*(b+2):=PermissionRightDeclaredRows.length_ F b
  have digits:Fintype.card (Used F)≤n:=by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun v:Fin n=>v∈Set.range (owner F))
  have mid:=PermissionExposedOriginalRows.printed F three a V H (.constant 0) w old cap v M safe used mass
    (by change V.eval v+0*total F≤2^b;rw [used];omega) (by rw [oa];omega) (by change old.eval v+F.length+PermissionDiagonalOrder.total F*(b+2)≤cap.eval v;rw [oa,capValue];omega)
  have second:Writes (cap.eval v) (old.eval v) middle M S:=by
    dsimp only [middle,tmp];rw [←PermissionRightDeclaredRows.original_rows F b];exact mid
  have tailProof:=PermissionRightDeclaredRows.tail_ w a.vars v S (by rw [ready.vars];exact (by omega:n≤2^b))
  rw [ready.vars] at tailProof
  have last:=sound tailProof S (fun _ j=>False.elim (Nat.not_lt_zero _ j)) ending cap (Nat.zero_le _)
    (by rw [end_,capValue])
  have part:=PermissionExposedWriting.append _ _ head middle m M S (by omega) first (oa ▸ second)
  have through:=PermissionExposedWriting.append _ _ (head++middle) tail_ m S _ (by rw [List.length_append];omega) part
    (by rw [List.length_append,←Nat.add_assoc,←end_];exact last)
  refine ⟨l,?_⟩;rw [exact_]
  change Writes _ _ _ m (rows 0 m ((fir.rows v++sec.rows v)++_));rw [rows_append,rows_append];exact through
#print axioms write_
end Paper7.PermissionRightDeclaredSerializer

