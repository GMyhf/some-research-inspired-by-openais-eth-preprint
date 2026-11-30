import Paper7.PermissionGeneralPhaseRow

/-! Execute the selected row spelling at its true output address. -/
namespace Paper7.PermissionGeneralPhaseRowExecution
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedSourceLocation PermissionExposedWriting
open PermissionRecordChunks PermissionGeneralPhaseRow PermissionFixedPhaseBytes
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary
def program (a:Layout d) (H E R s w dst cap:Term d):Family d:=
  render (PermissionGeneralPhaseRow.single a.ptr a.vars H E w s R) dst cap
theorem row_length (F:CNF (Fin n)) (r:Fin F.length) (w:ℕ):
    (row w (signedRow F r)).length=1+F[r].length*(w+2):=by rw [PermissionFixedRecordCycles.row_length,signedRow,List.length_ofFn]
theorem printed (F:CNF (Fin n)) (a:Layout d) (H E R s w dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (pre:Ready F a v m)
    (c:Fin F.length) (mass:H.eval v=total F) (prefix_:E.eval v=total (F.take c.val)) (rr:R.eval v=F[c].length)
    (ss:s.eval v=PermissionExposedInputFile.start F c.val) (bits:n*(total F+1)≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+1+R.eval v*(w.eval v+2)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (row (w.eval v) (signedRow F c)) m (rows 0 m ((program a H E R s w dst cap).rows v)):=by
  have proof:=actual F c a H E w s R v m pre mass prefix_ ss rr bits
  apply sound proof m (fun _ _=>rfl) dst cap space
  rw [row_length,←rr];omega
#print axioms printed
end Paper7.PermissionGeneralPhaseRowExecution

