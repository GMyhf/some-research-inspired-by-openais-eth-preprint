import Paper7.AlgebraPermissionExposedDepthLiteral
import Paper7.AlgebraPermissionExposedPathLetters

/-! The private path emits each actual width-two clause. Only its
first port at depth zero may consult the original compact owner bank;
the second port is always a chronological private variable. -/
namespace Paper7.PermissionExposedLinkWriter
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedUsed PermissionExposedCompactRank
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedCompactOwner
  PermissionExposedSubdivisionBytes PermissionExposedDepthLiteral PermissionExposedPathLetters
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitEncoding.Code
open scoped Classical

def first (dst:Term d):=dst.plus (.constant 3)
def second (dst w:Term d):=(first dst).plus (w.plus (.constant 1))
def rightT (V e k j:Term d):=(V.plus j).plus (k.times e)
def write (a:Layout d) (V e k j w dst cap:Term d) (t:Fin 3):Family d:=
  .seq (.seq (PermissionExposedRecordWriter.unary (.constant 2) dst)
    (PermissionExposedDepthLiteral.family a V e k j w dst (first dst) cap (fun _=>!(PermissionClauseTransfer.forbidden t).1)))
    (PermissionExposedRecordWriter.literal w (rightT V e k j) dst (second dst w) cap (fun _=>!(PermissionClauseTransfer.forbidden t).2))

theorem bytes {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (V e k j w dst cap:Term d) (t:Fin 3)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (i:Fin (total F))
    (used:V.eval v=Fintype.card (Used F)) (id_:e.eval v=i.val) (on_:j.eval v<k.eval v)
    (bits:V.eval v+k.eval v*total F≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+2*w.eval v+5≤cap.eval v):
    Writes (cap.eval v) (dst.eval v)
      (two (w.eval v) (left_ (V.eval v) (which F i) i.val (k.eval v) (j.eval v)) (right_ (V.eval v) i.val (k.eval v) (j.eval v)) t)
      m (rows 0 m ((write a V e k j w dst cap t).rows v)):=by
  let u:=unary_ 2;let S:=rows 0 m ((PermissionExposedRecordWriter.unary (.constant 2) dst).rows v)
  let lit:=PermissionExposedDepthLiteral.family a V e k j w dst (first dst) cap (fun _=>!(PermissionClauseTransfer.forbidden t).1)
  let T:=rows 0 S (lit.rows v);let l:=left_ (V.eval v) (which F i) i.val (k.eval v) (j.eval v)
  let f:=literal_ (w.eval v) l (!(PermissionClauseTransfer.forbidden t).1)
  have ul:u.length=3:=rfl
  have fl:f.length=w.eval v+1:=by simp only [f,literal_,List.length_cons,field_length]
  have base:(first dst).eval v=dst.eval v+u.length:=rfl
  have after:(second dst w).eval v=dst.eval v+(u++f).length:=by
    change dst.eval v+3+(w.eval v+1)=_;rw [List.length_append,ul,fl];omega
  have start:=PermissionExposedRecordWriter.unary_bytes (.constant 2) dst v m (cap.eval v) (by change dst.eval v+2≤_;omega)
  have hs:Ready F a v S:=retained h (fun z hz=>start.2 z (by omega) (Or.inl (hz.trans_le space)))
  have lhs:=PermissionExposedDepthLiteral.written F three a V e k j w dst (first dst) cap (fun _=>!(PermissionClauseTransfer.forbidden t).1)
    v S hs i used id_ on_.le bits (by rw [base,ul];omega) (by rw [base,ul];omega)
  have left:Writes (cap.eval v) (dst.eval v+u.length) f S T:=by rw [←base];exact lhs
  have leading:=PermissionExposedWriting.append (cap.eval v) (dst.eval v) u f m S T (by rw [ul];omega) start left
  have rv:(rightT V e k j).eval v=right_ (V.eval v) i.val (k.eval v) (j.eval v):=by simp only [rightT,right_,Term.plus,Term.times_value,Term.eval,Bin.eval,id_]
  have next:=Nat.mul_le_mul_left (k.eval v) i.isLt
  rw [Nat.mul_succ] at next
  have valid:(rightT V e k j).eval v<2^w.eval v:=by rw [rv,right_];omega
  have rhs:=PermissionExposedRecordWriter.literal_bytes w (rightT V e k j) dst (second dst w) cap (fun _=>!(PermissionClauseTransfer.forbidden t).2)
    v T (by rw [after,List.length_append,ul,fl];omega) valid
  rw [after,rv] at rhs
  apply PermissionExposedWriting.append (cap.eval v) (dst.eval v) (u++f) _ m T _ (by rw [List.length_append,ul,fl];omega) leading
  simpa only [write,Family.rows,rows_append,T,S,lit,literal_] using rhs

def program (a:Layout d) (V e x y z j w dst cap:Term d):Family d:=
  cases_ x y j (write a V e (lengthT x y z) j w dst cap)

theorem path {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (V e x y z j w dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (i:Fin (total F))
    (used:V.eval v=Fintype.card (Used F)) (id_:e.eval v=i.val)
    (on_:j.eval v<(PermissionClausePath.letters (x.eval v) (y.eval v) (z.eval v)).length)
    (bits:V.eval v+(lengthT x y z).eval v*total F≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+2*w.eval v+5≤cap.eval v):
    let k:=(lengthT x y z).eval v;let p:=PermissionClausePath.letters (x.eval v) (y.eval v) (z.eval v)
    Writes (cap.eval v) (dst.eval v) (two (w.eval v) (left_ (V.eval v) (which F i) i.val k (j.eval v))
      (right_ (V.eval v) i.val k (j.eval v)) (p[j.eval v]'on_)) m (rows 0 m ((program a V e x y z j w dst cap).rows v)):=by
  dsimp only;rw [program,printed]
  rw [show (PermissionClausePath.letters (x.eval v) (y.eval v) (z.eval v))[j.eval v]'on_=kind (x.eval v) (y.eval v) (j.eval v)
    from at_index _ _ _ ⟨_,on_⟩]
  exact bytes F three a V e (lengthT x y z) j w dst cap _ v m h i used id_ (by rwa [len_eval,←word_length]) bits space room

#print axioms bytes
#print axioms path
end Paper7.PermissionExposedLinkWriter
