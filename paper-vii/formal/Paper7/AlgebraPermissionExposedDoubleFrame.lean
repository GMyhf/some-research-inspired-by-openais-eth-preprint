import Paper7.AlgebraPermissionExposedHostData
import Paper7.AlgebraPermissionExposedQueryAt

/-! A complete outgoing request names its signed augmented formula
and the executable native host description for the very same point.
Both fields have their own genuine terminator and variable length. -/
namespace Paper7.PermissionExposedDoubleFrame
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
  PermissionExposedSheetBudget PermissionExposedScheduledSigned PermissionExposedQueryBatch
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

noncomputable def bytes_ {q:ℕ} (F:CNF (Fin q)) (A x y z:ℕ) (P:Family 7) (s n:Term 7):List Bool:=
  PermissionExposedProtectedFrame.bytes (sheet F x y z) (bytes A)++
    PermissionExposedProtectedFrame.bytes (PermissionExposedHostData.file F x y z P s n) (PermissionExposedHostBudget.upper n A)
def cells (n:Term 7) (A:ℕ):=span (bytes A)+span (PermissionExposedHostBudget.upper n A)
def cellsT (n:Term 7) (A:Term d):=(spanT (boundT A)).plus (spanT (PermissionExposedHostBudget.upperT n A))
theorem cells_eval (n:Term 7) (A:Term d) (v:Fin d→ℕ):(cellsT n A).eval v=cells n (A.eval v):=by
  change (spanT (boundT A)).eval v+(spanT (PermissionExposedHostBudget.upperT n A)).eval v=_
  rw [size_,size_,evaluated,PermissionExposedHostBudget.upper_eval];rfl
theorem length_ {q:ℕ} (F:CNF (Fin q)) (A x y z:ℕ) (P:Family 7) (s n:Term 7):
    (bytes_ F A x y z P s n).length=cells n A:=by
  rw [bytes_,List.length_append,PermissionExposedProtectedFrame.span,PermissionExposedProtectedFrame.span];rfl

def program (P:Family 7) (s n:Term 7) (a:Layout d) (A x y z dst cap:Term d):Family d:=
  .seq (PermissionExposedProtectedFrame.program (fun b=>PermissionExposedUnadvisedQuery.program a x y z b cap) (boundT A) dst)
    (PermissionExposedProtectedFrame.program (fun b=>PermissionExposedHostData.program P s n a A x y z b cap)
      (PermissionExposedHostBudget.upperT n A) (dst.plus (spanT (boundT A))))

theorem written {q:ℕ} (F:CNF (Fin q)) (three:∀C∈F,C.length≤3) (P:Family 7) (s n:Term 7) (a:Layout d)
    (A x y z dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (nv:q≤A.eval v) (nr:F.length≤A.eval v)
    (nh:total F≤A.eval v) (xx:x.eval v≤A.eval v) (yy:y.eval v≤A.eval v) (zz:z.eval v≤A.eval v)
    (early:a.end_.eval v≤dst.eval v) (room:dst.eval v+cells n (A.eval v)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (bytes_ F (A.eval v) (x.eval v) (y.eval v) (z.eval v) P s n) m
      (rows 0 m ((program P s n a A x y z dst cap).rows v)):=by
  let K:=boundT A;let U:=PermissionExposedHostBudget.upperT n A;let off:=dst.plus (spanT K)
  let f:=sheet F (x.eval v) (y.eval v) (z.eval v)
  let g:=PermissionExposedHostData.file F (x.eval v) (y.eval v) (z.eval v) P s n
  let first_:=fun b=>PermissionExposedUnadvisedQuery.program a x y z b cap
  let second_:=fun b=>PermissionExposedHostData.program P s n a A x y z b cap
  let win:=PermissionExposedProtectedFrame.program first_ K dst
  let mid:=rows 0 m (win.rows v)
  have k_:K.eval v=bytes (A.eval v):=evaluated ..
  have u_:U.eval v=PermissionExposedHostBudget.upper n (A.eval v):=PermissionExposedHostBudget.upper_eval ..
  have budget:dst.eval v+(6*K.eval v+2)+(6*U.eval v+2)≤cap.eval v:=by rw [k_,u_,Nat.add_assoc];exact room
  have gap:off.eval v=dst.eval v+(6*K.eval v+2):=by change dst.eval v+(spanT K).eval v=_;rw [size_];rfl
  have small:f.length≤K.eval v:=k_ ▸ fits F _ _ _ _ nv nr nh xx yy zz
  have bnd:=PermissionExposedHostBudget.bound F (A.eval v) (x.eval v) (y.eval v) (z.eval v) n nv nr nh xx yy zz
  have size_:g.length≤U.eval v:=by rw [u_];exact (NativeBinary.view_length ..).le.trans (bnd.1.trans bnd.2)
  have lhs:=PermissionExposedProtectedFrame.printed first_ K dst v m f (a.end_.eval v) (cap.eval v) early small (by omega) (by
    intro b before enough state keep
    exact PermissionExposedUnadvisedQuery.printed F three a x y z b cap v state (retained h keep) before ((Nat.add_le_add_left small _).trans enough))
  have saved:agree (a.end_.eval v) mid m:=fun j hj=>lhs.2 _ (by omega) (.inl (hj.trans_le early))
  have rhs:=PermissionExposedProtectedFrame.printed second_ U off v mid g (a.end_.eval v) (cap.eval v) (by omega) size_ (by omega) (by
    intro b before enough state keep
    exact PermissionExposedHostData.written F three P s n a A x y z b cap v state (retained h (fun j hj=>(keep j hj).trans (saved j hj)))
      nv nr nh xx yy zz before ((Nat.add_le_add_left size_ _).trans enough))
  let left_:=PermissionExposedProtectedFrame.bytes f (K.eval v)
  have l:left_.length=6*K.eval v+2:=PermissionExposedProtectedFrame.span ..
  have firstPos:off.eval v=dst.eval v+left_.length:=gap.trans (congrArg (dst.eval v+·) l.symm)
  rw [firstPos] at rhs
  have joined:=PermissionExposedWriting.append (cap.eval v) (dst.eval v) left_ _ m mid _ (by omega) lhs rhs
  dsimp only [left_] at joined;rw [k_,u_] at joined
  rw [program,Family.rows,rows_append]
  exact joined

#print axioms written
end Paper7.PermissionExposedDoubleFrame
