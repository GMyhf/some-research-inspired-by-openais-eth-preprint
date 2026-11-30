import Paper7.AlgebraPermissionExposedPlacedCore
import Paper7.NativeBinaryCopy

/-! A requested physical host window is copied directly from the
actual placement of the actual subformula. The original CNF and all
earlier query records survive each iteration. -/
namespace Paper7.PermissionExposedHostSlice
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedTrimmedRecords PermissionExposedPathLetters
  PermissionExposedSignedSerializer NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

noncomputable def file {n:ℕ} (F:CNF (Fin n)) (x y z:ℕ) (P:Family 7) (start len:Term 4):List Bool:=
  let G:=formula F x y z;let v:=PermissionExposedAutomaticLayout.dim G
  let m:=rows 0 (memory (write G)) (PermissionExposedAutomaticLayout.program.rows v)
  view (rows 0 m (P.rows (PermissionBareLayoutContinuation.env G))) (start.eval v) (len.eval v)
def program (P:Family 7) (start len:Term 4) (a:Layout d) (V H x y z w dst cap:Term d):Family d:=
  let args:=PermissionExposedCoreFile.args V a.rows_ H x y z w
  let off:=PermissionExposedMeasuredSigned.high cap
  .seq (PermissionExposedPlacedCore.program P (start.plus len) a V H x y z w off)
    (copyTemplate (Family.Window.term args len) (off.plus (Family.Window.term args start)) dst)

theorem written {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (P:Family 7) (start len:Term 4)
    (a:Layout d) (V H x y z w dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m)
    (used:V.eval v=Fintype.card (Used F)) (occ:H.eval v=total F)
    (width_:w.eval v=PermissionIndexedFile.width (namesCount F (length (x.eval v) (y.eval v) (z.eval v)))
      (formula F (x.eval v) (y.eval v) (z.eval v)).length) (early:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+(file F (x.eval v) (y.eval v) (z.eval v) P start len).length≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (file F (x.eval v) (y.eval v) (z.eval v) P start len) m
      (rows 0 m ((program P start len a V H x y z w dst cap).rows v)):=by
  let G:=formula F (x.eval v) (y.eval v) (z.eval v);let dim:=PermissionExposedAutomaticLayout.dim G
  let actual:=rows 0 (rows 0 (memory (write G)) (PermissionExposedAutomaticLayout.program.rows dim)) (P.rows (PermissionBareLayoutContinuation.env G))
  let off:=PermissionExposedMeasuredSigned.high cap;let args:=PermissionExposedCoreFile.args V a.rows_ H x y z w
  let sub:=PermissionExposedPlacedCore.program P (start.plus len) a V H x y z w off;let mid:=rows 0 m (sub.rows v)
  let xs:=file F (x.eval v) (y.eval v) (z.eval v) P start len
  have nxs:xs.length=len.eval dim:=view_length .. 
  have sc:off.eval v=cap.eval v+1:=rfl
  have before:dst.eval v≤cap.eval v:=(Nat.le_add_right ..).trans room
  obtain ⟨in_,after_⟩:=PermissionExposedPlacedCore.evaluated F three P (start.plus len) a V H x y z w off v m h used occ width_ (by rw [sc];omega)
  have corr:=PermissionExposedCoreFile.values F a.rows_ V H x y z w v used occ h.rows_ width_
  have pv (p:Term 4):(Family.Window.term args p).eval v=p.eval dim:=(Family.Window.term_value ..).trans (congrArg p.eval corr)
  have sv:(off.plus (Family.Window.term args start)).eval v=off.eval v+start.eval dim:=by change off.eval v+(Family.Window.term args start).eval v=_;rw [pv]
  have space:dst.eval v+len.eval dim≤off.eval v+start.eval dim:=by
    change dst.eval v+xs.length≤cap.eval v at room
    rw [nxs] at room
    rw [sc];exact room.trans ((Nat.le_succ _).trans (Nat.le_add_right ..))
  have same:view mid (off.eval v+start.eval dim) (len.eval dim)=xs:=by
    change view mid _ _=view actual (start.eval dim) (len.eval dim)
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    rw [Nat.add_assoc]
    apply after_;change start.eval dim+i.val<start.eval dim+len.eval dim
    exact Nat.add_lt_add_left i.isLt _
  rw [program,Family.rows,rows_append,copy_template,pv,sv]
  change Writes _ _ xs m (rows 0 mid (copyRows _ _ _))
  rw [Writes,nxs]
  constructor
  · exact (copy_value _ _ _ mid (.inr space)).trans same
  · intro j hj outside;exact (copy_other _ _ _ j mid outside).trans (in_ j (by omega))

#print axioms written
end Paper7.PermissionExposedHostSlice
