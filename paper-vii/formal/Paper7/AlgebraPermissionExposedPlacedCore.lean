import Paper7.AlgebraPermissionExposedFreshWindow
import Paper7.AlgebraPermissionExposedCoreFile
import Paper7.PermissionBareLayoutContinuation

/-! Each original interpolation point immediately constructs the
true unpadded clause bytes in fresh work space, then performs the
actual first-fit placement and the chosen continuation on that core.
No copy of the host, its incidence table or its schedule is an input. -/
namespace Paper7.PermissionExposedPlacedCore
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedTrimmedRecords PermissionExposedPathLetters
  PermissionExposedSignedSerializer PermissionExposedSampleSizes PermissionExposedRawLayoutFile
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical Matrix

def program (P:Family 7) (keep:Term 4) (a:Layout d) (V H x y z w off:Term d):Family d:=
  let args:=PermissionExposedCoreFile.args V a.rows_ H x y z w
  let sub:=PermissionBareLayoutContinuation.program P keep
  let write_:=PermissionExposedSignedSerializer.program a V H x y z (.constant 0) w off (off.plus (args 2))
  .seq write_ (PermissionExposedFreshWindow.program sub PermissionExposedSourceFlags.L keep args off)

theorem evaluated {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (P:Family 7) (keep:Term 4)
    (a:Layout d) (V H x y z w off:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m)
    (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F)
    (width_:w.eval v=PermissionIndexedFile.width (namesCount F (length (x.eval v) (y.eval v) (z.eval v)))
      (formula F (x.eval v) (y.eval v) (z.eval v)).length) (src:a.end_.eval v≤off.eval v):
    let G:=formula F (x.eval v) (y.eval v) (z.eval v);let env:=PermissionBareLayoutContinuation.env G
    let term:=rows 0 m ((program P keep a V H x y z w off).rows v)
    (agree (off.eval v) term m) ∧ ∀j<keep.eval (PermissionExposedAutomaticLayout.dim G),
      term (off.eval v+j:ℕ)=rows 0 (rows 0 (memory (write G)) (PermissionExposedAutomaticLayout.program.rows (PermissionExposedAutomaticLayout.dim G))) (P.rows env) j:=by
  let G:=formula F (x.eval v) (y.eval v) (z.eval v);let f:=write G
  let args:=PermissionExposedCoreFile.args V a.rows_ H x y z w
  let dim:=PermissionExposedAutomaticLayout.dim G;let A:=PermissionBareLayoutContinuation.program P keep
  let top:=off.plus (args 2)
  let emit_:=PermissionExposedSignedSerializer.program a V H x y z (.constant 0) w off top
  let mid:=rows 0 m (emit_.rows v)
  have exact_:Family.Window.args args v=dim:=PermissionExposedCoreFile.values F a.rows_ V H x y z w v used occ h.rows_ width_
  have l:(args 2).eval v=f.length:=congrFun exact_ 2
  have size:PermissionExposedSourceFlags.L.eval (Family.Window.args args v)=f.length:=l
  have write_:=PermissionExposedCoreFile.written F three a V H x y z w off top v m h used occ width_ src
    (by change off.eval v+f.length≤off.eval v+(args 2).eval v;rw [l])
  have read_:view mid (off.eval v) f.length=f:=write_.1
  obtain ⟨keep_,out⟩:=PermissionExposedFreshWindow.evaluated A PermissionExposedSourceFlags.L keep args off v mid f size read_
  rw [exact_] at out
  have real:=PermissionBareLayoutContinuation.evaluated G P keep (memory f)
  dsimp only;rw [program,Family.rows,rows_append]
  constructor
  · intro i hi
    exact (keep_ i hi).trans (write_.2 i (by change i≤off.eval v+(args 2).eval v;omega) (Or.inl hi))
  · intro j hj;exact (out j hj).trans (real j hj)

#print axioms evaluated
end Paper7.PermissionExposedPlacedCore
