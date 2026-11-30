import Paper7.PermissionRightDeclaredSerializer
import Paper7.AlgebraPermissionExposedUsedRun
import Paper7.AlgebraPermissionExposedOccurrenceCounter
import Paper7.AlgebraPermissionExposedWidthRun
import Paper7.AlgebraPermissionRightBareGeometry
import Paper7.PermissionBareHeaderProgram

/-! Derive the old occurrence total, the actual number of live names
and the widened pointer width inside one row program. Its returned
length is written on tape before the exact canonical bytes. -/
namespace Paper7.PermissionRightDeclaredRun
open DefinitionalCNF PermissionExposedSourceLocation PermissionRightDeclaredSerializer PermissionRightDeclaredNames
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree NativeBinary
open PermissionExposedReplySlice
def base_:Layout 4:=PermissionExposedSourceLocation.original
def S (a:Layout d):Term d:=(a.vars.plus (a.rows_.plus a.vars)).plus (.constant 1)
def limit_ (L n:Term d):Term d:=let x:=(L.plus n).plus (.constant 1);(Term.constant 256).times (x.times x)
def used_:Term 6:=index
def at7:Layout 7:=base_.up.up.up
def occurrence:Term 7:=((index (k:=4)).up).up
def len:=length_ (index (k:=6)) at7.rows_ at7.vars occurrence
def core:Family 7:=.seq (code at7 used_.up occurrence index at7.end_) (PermissionExposedAnswerPrefix.program at7.end_ len)
def measured:Family 6:=PermissionExposedWidthRun.program core base_.up.up.end_ (S base_.up.up) (limit_ base_.up.up.bytes_ base_.up.up.vars)
def rank_:Family 5:=PermissionExposedUsedRun.program measured base_.up base_.up.end_ (limit_ base_.up.bytes_ base_.up.vars)
def program:Family 4:=.seq PermissionExposedRankRun.program (PermissionExposedOccurrenceCounter.select_ base_.ptr base_.rows_ base_.bytes_ rank_)
def bound (L n:ℕ):=256*((L+n+1)*(L+n+1))
theorem limit_value (L n:Term d) (v:Fin d→ℕ):(limit_ L n).eval v=bound (L.eval v) (n.eval v):=by
  simp only [limit_,Term.times_value,Term.plus,Term.eval,Bin.eval];rfl
theorem space (F:CNF (Fin n)) (three:∀C∈F,C.length≤3):
    let t:=(PermissionIndexedFile.write (target F)).length;2*t+1≤bound (PermissionIndexedFile.write F).length n:=by
  let L:=(PermissionIndexedFile.write F).length;let m:=F.length;let h:=PermissionDiagonalOrder.total F
  let b:=PermissionIndexedFile.width n (m+n);let U:=L+n+1
  have smallm:m≤L:=(PermissionBareHeader.limits F).2
  have total:h≤3*m:=by dsimp only [h];rw [←PermissionDiagonalOrder.measured];exact PermissionRightBareGeometry.occurrences F three
  have bit:b≤2*(n+(m+n)+1):=(PermissionExposedMeasuredWidth.bounded _ (Nat.succ_pos _)).1
  have old: (PermissionIndexedFile.clauses b (rename (names F) F)).length=m+h*(b+2):=PermissionRightDeclaredRows.length_ F b
  have tail_:=PermissionRightDeclaredRows.tail_length n b
  have f:(PermissionIndexedFile.write (target F)).length=3*b+1+(m+n)+(h+2*n)*(b+2):=by
    have whole:PermissionIndexedFile.write (target F)=PermissionExposedInputFile.header n (m+n) b++
        (PermissionIndexedFile.clauses b (rename (names F) F)++PermissionIndexedFile.clauses b (tails n)):=by
      rw [show PermissionIndexedFile.write (target F)=PermissionExposedInputFile.header n (target F).length (PermissionIndexedFile.width n (target F).length)++
        PermissionIndexedFile.clauses (PermissionIndexedFile.width n (target F).length) (target F) from rfl,PermissionRightDeclaredNames.length_,PermissionRightDeclaredRows.body]
    rw [whole,List.length_append,List.length_append,old,tail_,PermissionExposedInputFile.header_len];ring
  have ub:b+2≤6*U:=by dsimp [U];omega
  have uh:h+2*n≤5*U:=by dsimp [U];omega
  have up:1≤U:=Nat.succ_pos _
  have sq:U≤U*U:=Nat.le_mul_of_pos_left _ up
  have prod_:=Nat.mul_le_mul uh ub
  dsimp only;rw [f];change _≤256*(U*U);nlinarith only [prod_,smallm,total,bit,up,sq,show n+m+1≤U by dsimp [U];omega,show b≤6*U by omega]
theorem computed (F:CNF (Fin n)) (three:∀C∈F,C.length≤3):
    let v:=PermissionBareHeader.dims F;let m:=rows 0 (memory (PermissionIndexedFile.write F)) (program.rows v)
    let xs:=PermissionIndexedFile.write (target F);Head m 0 xs.length ∧ view m (xs.length+1) xs.length=xs:=by
  let xs:=PermissionIndexedFile.write (target F);let src:=PermissionIndexedFile.write F;let v:=PermissionBareHeader.dims F
  let q:=rows 0 (memory src) (PermissionExposedRankRun.program.rows v)
  let r:=Fintype.card (CNFCloning.Position F);let d:=Fintype.card (PermissionExposedUsed.Used F);let b:=PermissionIndexedFile.width n (F.length+n)
  let v5:=extend v r;let v6:=extend v5 d;let v7:=extend v6 b
  have pre:Ready F base_ v q:=from_file F three v ⟨rfl,rfl,rfl,rfl⟩
  have pre5:=lift pre r
  let u:=rows 0 q ((PermissionExposedUsedRun.prepare base_.up base_.up.end_).rows v5)
  let lim:=bound src.length n
  obtain ⟨saved,next⟩:=PermissionExposedUsedRun.run F measured base_.up base_.up.end_ (limit_ base_.up.bytes_ base_.up.vars) v5 q pre5 le_rfl
  have pre6:=lift (retained pre5 saved) d
  have shape:(S base_.up.up).eval v6=n+(F.length+n)+1:=by change base_.up.up.vars.eval v6+(base_.up.up.rows_.eval v6+base_.up.up.vars.eval v6)+1=_;rw [pre6.vars,pre6.rows_]
  let t:=rows 0 u ((PermissionExposedWidthRun.prepare base_.up.up.end_ (S base_.up.up)).rows v6)
  obtain ⟨keep,width⟩:=PermissionExposedWidthRun.run core base_.up.up.end_ (S base_.up.up) (limit_ base_.up.up.bytes_ base_.up.up.vars) v6 u (by rw [shape];omega)
  have pre7:Ready F at7 v7 t:=lift (retained pre6 keep) b
  have sig:=write_ F three at7 used_.up occurrence index at7.end_ v7 t pre7
    (by rw [Term.lifted];rfl) (by rw [show occurrence.eval v7=r from rfl];exact PermissionDiagonalOrder.measured F) (by rfl) le_rfl
  let mid:=rows 0 t ((code at7 used_.up occurrence index at7.end_).rows v7)
  let end_:=rows 0 t (core.rows v7)
  have size:len.eval v7=xs.length:=sig.1.symm
  have source:view mid (at7.end_.eval v7) (len.eval v7)=xs:=by rw [size];exact sig.2.1
  have val:=PermissionExposedAnswerPrefix.computed at7.end_ len v7 mid
  have h:Head end_ 0 xs.length:=by change Head (rows 0 t (_++_)) _ _;rw [rows_append,←size];exact val.1
  have data:view end_ (xs.length+1) xs.length=xs:=by change view (rows 0 t (_++_)) _ _=_;rw [rows_append,←size];exact val.2.trans source
  let out:=rows 0 (memory src) (program.rows v)
  have picked:=PermissionExposedOccurrenceCounter.picked F base_.ptr base_.rows_ base_.bytes_ rank_ v rfl rfl rfl
  have same:agree lim out end_:=by
    intro j hj
    change rows 0 (memory src) (_++_) _=_;rw [rows_append,picked]
    have a:=next j (by rw [limit_value,pre5.len,pre5.vars];exact hj.trans (Nat.lt_succ_self _))
    have z:=width j (by rw [limit_value,pre6.len,pre6.vars];exact hj.trans (Nat.lt_succ_self _))
    rw [shape] at z;exact a.trans z
  have bound_:2*xs.length+1≤lim:=space F three
  change Head out 0 xs.length ∧ view out (xs.length+1) xs.length=xs
  refine ⟨⟨fun i hi=>(same (0+i) (by omega)).trans (h.1 i hi),(same (0+xs.length) (by omega)).trans h.2⟩,?_⟩
  apply Eq.trans _ data;apply view_congr;intro i hi;exact same (xs.length+1+i) (by omega)
#print axioms space
#print axioms computed
end Paper7.PermissionRightDeclaredRun

