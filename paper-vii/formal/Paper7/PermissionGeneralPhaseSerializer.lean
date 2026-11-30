import Paper7.PermissionGeneralPhaseRows
import Paper7.PermissionRightDeclaredSerializer

/-! All cloned clauses and every cyclic implication share one compact
file with the genuine widened variable namespace and pointer width. -/
namespace Paper7.PermissionGeneralPhaseSerializer
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedSourceLocation
open PermissionExposedWriting PermissionRecordChunks PermissionFixedPhaseBytes PermissionFixedPhaseCycle
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary
open PermissionRightDeclaredSerializer (headSize oldSize tailSize)
def vars_ (n H:Term d):=n.times (H.plus (.constant 1))
def length_ (w m n H:Term d):=(headSize w).plus ((oldSize w m H).plus (tailSize w (vars_ n H)))
def code (a:Layout d) (H w dst:Term d):Family d:=
  let vs:=vars_ a.vars H;let len:=length_ w a.rows_ a.vars H;let cap:=dst.plus len
  let old:=dst.plus (headSize w);let ending:=old.plus (oldSize w a.rows_ H)
  .seq (.seq (PermissionExposedRecordWriter.header w vs (a.rows_.plus vs) dst cap)
    (PermissionGeneralPhaseRows.program a H w old cap))
    (render (PermissionFixedRecordCycles.body w H a.vars) ending cap)
theorem vars_value (n H:Term d) (v:Fin d→ℕ):(vars_ n H).eval v=n.eval v*(H.eval v+1):=by rw [vars_,Term.times_value];rfl
theorem old_count (F:CNF (Fin n)) (b:ℕ):(rows_ b (stamp (total F) 0 (number F))).length=F.length+total F*(b+2):=by
  rw [←PermissionGeneralPhaseRows.all_bytes,PermissionGeneralPhaseRows.prefix_length _ _ _ le_rfl,List.take_length]
theorem cycles_len (b n h:ℕ):(rows_ b (cycles_ n h)).length=n*(h+1)*(2*b+5):=by
  have grouped (i:ℕ):(rows_ b (PermissionFixedPhaseCycle.group_ h i)).length=(h+1)*(2*b+5):=by
    rw [rows_,PermissionFixedPhaseCycle.group_,List.flatMap_map]
    apply PermissionExposedRecordScan.tlen;intro j _;rw [PermissionFixedRecordCycles.row_length];change 1+2*(b+2)=2*b+5;omega
  rw [rows_,cycles_,List.flatMap_assoc]
  have t:=PermissionExposedRecordScan.tlen (fun i=>rows_ b (PermissionFixedPhaseCycle.group_ h i)) n ((h+1)*(2*b+5)) (fun i _=>grouped i)
  exact t.trans (Nat.mul_assoc ..).symm
theorem write_ (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d)
    (H w dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (pre:Ready F a v m) (mass:H.eval v=total F)
    (dim:w.eval v=width (n*(total F+1)) (F.length+n*(total F+1))) (space:a.end_.eval v≤dst.eval v):
    let f:=PermissionFixedPhaseCloning.formula F;let len:=length_ w a.rows_ a.vars H
    (write f).length=len.eval v ∧ Writes (dst.eval v+len.eval v) (dst.eval v) (write f) m (rows 0 m ((code a H w dst).rows v)):=by
  let b:=w.eval v;let f:=PermissionFixedPhaseCloning.formula F;let s:=n*(total F+1)
  let cap:=dst.plus (length_ w a.rows_ a.vars H);let old:=dst.plus (headSize w);let ending:=old.plus (oldSize w a.rows_ H)
  let head:=PermissionExposedInputFile.header s (F.length+s) b
  let middle:=rows_ b (stamp (total F) 0 (number F));let tail_:=rows_ b (cycles_ n (total F))
  have exact_:write f=head++middle++tail_:=by
    have z:write f=PermissionExposedInputFile.header s f.length (width s f.length)++clauses (width s f.length) f:=rfl
    rw [z,PermissionFixedPhaseCloning.length_,show width s (F.length+n*(total F+1))=b from dim.symm,PermissionFixedPhaseCycle.bytes,List.append_assoc]
  have hl:head.length=(headSize w).eval v:=by rw [show head.length=_ from PermissionExposedInputFile.header_len ..,headSize];simp only [Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
  have ml:middle.length=(oldSize w a.rows_ H).eval v:=by rw [show middle.length=_ from old_count F b];simp only [oldSize,Term.plus,Term.eval,Bin.eval,Term.times_value,pre.rows_,mass];rfl
  have tl:tail_.length=(tailSize w (vars_ a.vars H)).eval v:=by rw [show tail_.length=_ from cycles_len b n (total F)];simp only [tailSize,Term.plus,Term.eval,Bin.eval,Term.times_value,vars_value,pre.vars,mass];rfl
  have l:(write f).length=(length_ w a.rows_ a.vars H).eval v:=by rw [exact_,List.length_append,List.length_append,hl,ml,tl];change _+_+_= _+(_+_);omega
  have capValue:cap.eval v=dst.eval v+head.length+middle.length+tail_.length:=by rw [hl,ml,tl];change _+(_+(_+_))=_+_+_+_;omega
  have oa:old.eval v=dst.eval v+head.length:=congrArg (dst.eval v+·) hl.symm
  have end_:ending.eval v=dst.eval v+head.length+middle.length:=by change old.eval v+_=_;rw [oa,ml]
  have power:s+(F.length+s)+1≤2^b:=by dsimp only [b];rw [dim];exact Nat.le_pow_clog (by decide) _
  let vs:=vars_ a.vars H
  have vlen:vs.eval v=s:=by rw [vars_value,pre.vars,mass]
  let first_:=PermissionExposedRecordWriter.header w vs (a.rows_.plus vs) dst cap;let M:=rows 0 m (first_.rows v)
  have ff:=PermissionExposedRecordWriter.header_bytes w vs (a.rows_.plus vs) dst cap v m
    (by change dst.eval v+1+3*b≤_;rw [capValue];have size:head.length=3*b+1:=PermissionExposedInputFile.header_len ..;omega)
    (by rw [vlen];exact (by omega:s<2^b)) (by change a.rows_.eval v+vs.eval v<2^b;rw [pre.rows_,vlen];omega)
  have first:Writes (cap.eval v) (dst.eval v) head m M:=by
    have sum:(a.rows_.plus vs).eval v=F.length+s:=by change _+_= _;rw [pre.rows_,vlen]
    simpa only [sum,vlen] using ff
  have safe:=PermissionExposedSourceLocation.retained pre (fun j hj=>first.2 j (by omega) (.inl (hj.trans_le space)))
  let second_:=PermissionGeneralPhaseRows.program a H w old cap;let S:=rows 0 M (second_.rows v)
  have midL:middle.length=F.length+total F*(b+2):=old_count F b
  have mid:=PermissionGeneralPhaseRows.emitted F three a H w old cap v M safe mass
    (by change s≤2^b;omega) (by rw [oa];omega)
    (by change old.eval v+F.length+total F*(b+2)≤cap.eval v;rw [oa,capValue];omega)
  have ps:=PermissionFixedRecordCycles.table S 0 w H a.vars v (by rw [pre.vars,mass];change s≤2^b;omega)
  rw [pre.vars,mass] at ps
  have last:=sound ps S (fun _ j=>False.elim (Nat.not_lt_zero _ j)) ending cap (Nat.zero_le _) (by rw [end_,capValue])
  have part:=PermissionExposedWriting.append _ _ head middle m M S (by omega) first (oa ▸ mid)
  have through:=PermissionExposedWriting.append _ _ (head++middle) tail_ m S _ (by rw [List.length_append];omega) part
    (by rw [List.length_append,←Nat.add_assoc,←end_];exact last)
  refine ⟨l,?_⟩;rw [exact_]
  change Writes _ _ _ m (rows 0 m ((first_.rows v++second_.rows v)++_));rw [rows_append,rows_append];exact through
#print axioms write_
end Paper7.PermissionGeneralPhaseSerializer

