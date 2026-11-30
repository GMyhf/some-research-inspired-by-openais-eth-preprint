import Paper7.AlgebraPermissionExposedHostWidth
import Paper7.AlgebraPermissionExposedUsedRun
import Paper7.AlgebraPermissionExposedOccurrenceCounter

/-! Each original file determines both numerical core dimensions before
the real nonreflected placement and physical continuation execute.
The selected window is ready to be transmitted as query data. -/
namespace Paper7.PermissionExposedHostPoint
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedHostSlice PermissionExposedLinkBlocks
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

def withUsed (P:Family 7) (start len:Term 4) (a:Layout d) (H x y z dst cap:Term d):Family d:=
  PermissionExposedUsedRun.program (PermissionExposedHostWidth.program P start len a.up (idx d) H.up x.up y.up z.up dst.up cap.up)
    a (PermissionExposedMeasuredSigned.high cap) cap
def program (P:Family 7) (start len:Term 4) (a:Layout d) (x y z dst cap:Term d):Family d:=
  PermissionExposedOccurrenceCounter.select_ a.ptr a.rows_ a.bytes_ (withUsed P start len a.up (idx d) x.up y.up z.up dst.up cap.up)

theorem by_count {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (P:Family 7) (start len:Term 4) (a:Layout d) (H x y z dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (occ:H.eval v=total F)
    (space:a.end_.eval v≤dst.eval v) (room:dst.eval v+(PermissionExposedHostSlice.file F (x.eval v) (y.eval v) (z.eval v) P start len).length≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionExposedHostSlice.file F (x.eval v) (y.eval v) (z.eval v) P start len) m
      (rows 0 m ((withUsed P start len a H x y z dst cap).rows v)):=by
  let b:=PermissionExposedMeasuredSigned.high cap
  let body:=PermissionExposedHostWidth.program P start len a.up (idx d) H.up x.up y.up z.up dst.up cap.up
  let mid:=rows 0 m ((PermissionExposedUsedRun.prepare a b).rows v);let t:=extend v (Fintype.card (Used F))
  have lv (T:Term d):T.up.eval t=T.eval v:=Term.lifted ..
  obtain ⟨before_,run⟩:=PermissionExposedUsedRun.run F body a b cap v m h (by change _≤cap.eval v+1;omega)
  have before:agree (cap.eval v+1) mid m:=before_
  have ready:=lift (retained h (fun i hi=>before i (by omega))) (Fintype.card (Used F))
  have taken:=PermissionExposedHostWidth.written F three P start len a.up (idx d) H.up x.up y.up z.up dst.up cap.up t mid ready
    (idx_eval ..) ((lv _).trans occ)
    (by change a.end_.up.eval t≤_;rw [lv,lv];exact space) (by rw [lv,lv,lv,lv,lv];exact room)
  have result_:Writes (cap.eval v) (dst.eval v) (PermissionExposedHostSlice.file F (x.eval v) (y.eval v) (z.eval v) P start len) mid (rows 0 mid (body.rows t)):=by
    simpa only [lv] using taken
  exact PermissionExposedPhysicalLiteral.transport _ _ _ m _ _ (by omega) run (PermissionExposedMeasuredSigned.prior before result_)

theorem printed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (P:Family 7) (start len:Term 4) (a:Layout d) (x y z dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+(PermissionExposedHostSlice.file F (x.eval v) (y.eval v) (z.eval v) P start len).length≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionExposedHostSlice.file F (x.eval v) (y.eval v) (z.eval v) P start len) m
      (rows 0 m ((program P start len a x y z dst cap).rows v)):=by
  let H:=Fintype.card (Position F);let t:=extend v H
  have lv (T:Term d):T.up.eval t=T.eval v:=Term.lifted ..
  let body:=withUsed P start len a.up (idx d) x.up y.up z.up dst.up cap.up
  have run:=PermissionExposedOccurrenceCounter.picked F a.ptr a.rows_ a.bytes_ body v h.ptr h.rows_ h.len
  change Writes _ _ _ _ (rows 0 m ((PermissionExposedOccurrenceCounter.select_ _ _ _ body).rows v))
  rw [run]
  have result_:=by_count F three P start len a.up (idx d) x.up y.up z.up dst.up cap.up t m (lift h H)
    ((idx_eval v H).trans (measured F)) (by change a.end_.up.eval t≤_;rw [lv,lv];exact space)
    (by rw [lv,lv,lv,lv,lv];exact room)
  simpa only [lv] using result_

#print axioms printed
end Paper7.PermissionExposedHostPoint
