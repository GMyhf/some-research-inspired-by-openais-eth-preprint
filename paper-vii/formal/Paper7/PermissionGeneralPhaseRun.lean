import Paper7.PermissionGeneralPhaseSerializer
import Paper7.PermissionRightDeclaredRun

/-! A single measured document computes its occurrence total, rebuilt
namespace, rounded field width, full output and physical length prefix. -/
namespace Paper7.PermissionGeneralPhaseRun
open DefinitionalCNF PermissionExposedSourceLocation PermissionGeneralPhaseSerializer
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree NativeBinary PermissionExposedReplySlice
def S (n m H:Term d):=let s:=vars_ n H;(s.plus (m.plus s)).plus (.constant 1)
def word (b m n h:ℕ):=3*b+1+(m+h*(b+2)+n*(h+1)*(2*b+5))
def bound (L n:ℕ):=let s:=n*(L+1);2*word (2*(s+(L+s)+1)) L n L+1
def limit_ (L n:Term d):=let b:=(Term.constant 2).times (S n L L)
  ((Term.constant 2).times (length_ b L n L)).plus (.constant 1)
theorem len_value (w m n H:Term d) (v:Fin d→ℕ):(length_ w m n H).eval v=word (w.eval v) (m.eval v) (n.eval v) (H.eval v):=by
  simp only [length_,PermissionRightDeclaredSerializer.headSize,PermissionRightDeclaredSerializer.oldSize,
    PermissionRightDeclaredSerializer.tailSize,vars_value,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
theorem s_value (n m H:Term d) (v:Fin d→ℕ):(S n m H).eval v=n.eval v*(H.eval v+1)+(m.eval v+n.eval v*(H.eval v+1))+1:=by
  simp only [S,Term.plus,Term.eval,Bin.eval,vars_value]
theorem lim_value (L n:Term d) (v:Fin d→ℕ):(limit_ L n).eval v=bound (L.eval v) (n.eval v):=by
  simp only [limit_,Term.plus,Term.eval,Bin.eval,Term.times_value,len_value,s_value];rfl
theorem bound_mono {L n:ℕ} (small:n≤L):bound L n≤bound L L:=by dsimp only [bound,word];gcongr
theorem space (F:CNF (Fin n)):
    let a:=PermissionFixedPhaseCloning.formula F;2*(PermissionIndexedFile.write a).length+1≤bound (PermissionIndexedFile.write F).length n:=by
  let L:=(PermissionIndexedFile.write F).length;let h:=PermissionDiagonalOrder.total F;let m:=F.length;let s:=n*(h+1)
  let W:=PermissionIndexedFile.width s (m+s)
  have r:m≤L:=(PermissionBareHeader.limits F).2
  have occ:h≤L:=by
    have orig:(PermissionIndexedFile.write F).length=3*PermissionIndexedFile.width n F.length+1+m+h*(PermissionIndexedFile.width n F.length+2):=PermissionIndexedFile.length F
    have mul:=Nat.le_mul_of_pos_right h (by omega:0<PermissionIndexedFile.width n F.length+2);change h≤(PermissionIndexedFile.write F).length;omega
  have sz:PermissionIndexedFile.write (PermissionFixedPhaseCloning.formula F)=PermissionExposedInputFile.header s (m+s) W++
      (PermissionFixedPhaseBytes.rows_ W (PermissionFixedPhaseBytes.stamp h 0 (PermissionFixedPhaseBytes.number F))++
      PermissionFixedPhaseBytes.rows_ W (PermissionFixedPhaseCycle.cycles_ n h)):=by
    rw [show PermissionIndexedFile.write (PermissionFixedPhaseCloning.formula F)=PermissionExposedInputFile.header s
      (PermissionFixedPhaseCloning.formula F).length (PermissionIndexedFile.width s (PermissionFixedPhaseCloning.formula F).length)++
      PermissionIndexedFile.clauses (PermissionIndexedFile.width s (PermissionFixedPhaseCloning.formula F).length) (PermissionFixedPhaseCloning.formula F) from rfl,
      PermissionFixedPhaseCloning.length_,PermissionFixedPhaseCycle.bytes]
  have size:(PermissionIndexedFile.write (PermissionFixedPhaseCloning.formula F)).length=word W m n h:=by
    rw [sz,List.length_append,List.length_append,PermissionExposedInputFile.header_len,old_count,cycles_len];rfl
  have U:W≤2*(s+(m+s)+1):=(PermissionExposedMeasuredWidth.bounded _ (Nat.succ_pos _)).1
  have hi:W≤2*(n*(L+1)+(L+n*(L+1))+1):=by apply U.trans;dsimp only [s];gcongr
  dsimp only;rw [size];change 2*word W m n h+1≤bound L n;dsimp only [bound,word];gcongr
def a:=PermissionExposedSourceLocation.original
def after_:=a.up.up
def H:Term 6:=(index (k:=4)).up
def len:=length_ (index (k:=5)) after_.rows_ after_.vars H
def core:Family 6:=.seq (code after_ H index after_.end_) (PermissionExposedAnswerPrefix.program after_.end_ len)
def choose:Family 5:=PermissionExposedWidthRun.program core a.up.end_ (S a.up.vars a.up.rows_ index) (limit_ a.up.bytes_ a.up.vars)
def program:Family 4:=.seq PermissionExposedRankRun.program (PermissionExposedOccurrenceCounter.select_ a.ptr a.rows_ a.bytes_ choose)
theorem computed (F:CNF (Fin n)) (three:∀C∈F,C.length≤3):
    let v:=PermissionBareHeader.dims F;let m:=rows 0 (memory (PermissionIndexedFile.write F)) (program.rows v)
    let xs:=PermissionIndexedFile.write (PermissionFixedPhaseCloning.formula F);Head m 0 xs.length ∧ view m (xs.length+1) xs.length=xs:=by
  let xs:=PermissionIndexedFile.write (PermissionFixedPhaseCloning.formula F);let src:=PermissionIndexedFile.write F;let v:=PermissionBareHeader.dims F
  let q:=rows 0 (memory src) (PermissionExposedRankRun.program.rows v);let r:=Fintype.card (CNFCloning.Position F)
  let b:=PermissionIndexedFile.width (n*(r+1)) (F.length+n*(r+1));let v5:=extend v r;let v6:=extend v5 b
  have re:r=PermissionDiagonalOrder.total F:=PermissionDiagonalOrder.measured F
  have pre:Ready F a v q:=from_file F three v ⟨rfl,rfl,rfl,rfl⟩;have pre5:=lift pre r
  let s:=S a.up.vars a.up.rows_ index
  have shape:s.eval v5=n*(r+1)+(F.length+n*(r+1))+1:=by dsimp only [s];rw [s_value,pre5.vars,pre5.rows_,index_value]
  let t:=rows 0 q ((PermissionExposedWidthRun.prepare a.up.end_ s).rows v5)
  obtain ⟨keep,choice⟩:=PermissionExposedWidthRun.run core a.up.end_ s (limit_ a.up.bytes_ a.up.vars) v5 q (by rw [shape];omega)
  have pre6:Ready F after_ v6 t:=lift (retained pre5 keep) b
  have sig:=write_ F three after_ H index after_.end_ v6 t pre6 (show H.eval v6=PermissionDiagonalOrder.total F from re)
    (by change b=_;dsimp only [b];rw [re]) le_rfl
  let mid:=rows 0 t ((code after_ H index after_.end_).rows v6);let end_:=rows 0 t (core.rows v6)
  have size:len.eval v6=xs.length:=sig.1.symm
  have source:view mid (after_.end_.eval v6) (len.eval v6)=xs:=by rw [size];exact sig.2.1
  have val:=PermissionExposedAnswerPrefix.computed after_.end_ len v6 mid
  have head:Head end_ 0 xs.length:=by change Head (rows 0 t (_++_)) _ _;rw [rows_append,←size];exact val.1
  have data:view end_ (xs.length+1) xs.length=xs:=by change view (rows 0 t (_++_)) _ _=_;rw [rows_append,←size];exact val.2.trans source
  let out:=rows 0 (memory src) (program.rows v);let lim:=bound src.length n
  have picked:=PermissionExposedOccurrenceCounter.picked F a.ptr a.rows_ a.bytes_ choose v rfl rfl rfl
  have same:agree lim out end_:=by
    intro j hj;change rows 0 (memory src) (_++_) _=_;rw [rows_append,picked];rw [shape] at choice
    exact choice j (by rw [lim_value,pre5.len,pre5.vars];exact hj.trans (Nat.lt_succ_self _))
  have room:2*xs.length+1≤lim:=space F
  change Head out 0 xs.length ∧ view out (xs.length+1) xs.length=xs
  refine ⟨⟨fun i hi=>(same (0+i) (by omega)).trans (head.1 i hi),(same (0+xs.length) (by omega)).trans head.2⟩,?_⟩
  apply Eq.trans _ data;apply view_congr;intro i hi;exact same (xs.length+1+i) (by omega)
#print axioms space
#print axioms computed
end Paper7.PermissionGeneralPhaseRun

