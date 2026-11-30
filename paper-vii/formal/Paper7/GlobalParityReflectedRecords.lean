import Paper7.AlgebraPermissionExposedNativeHost
import Paper7.PermissionFixedSingleFile
import Paper7.GlobalParityNativeAddress

/-! All physical port fields for the positive reflected child. Each
field names the original seat reflected in its last coordinate, with the
same reserved/vacant component enumeration as the actual core. -/
noncomputable section
namespace Paper7.GlobalParityReflectedRecords
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedGeometry SourceSeats ExposureSeats
open PermissionExposedNativeSlots PermissionExposedRawLayoutFile PermissionExposedNativeHostWidth PermissionBarePortNumber
  PermissionBarePortSource PermissionBareSegmentAddress PermissionBarePortLookup PermissionBareVacantProgram PermissionBareLayoutContinuation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary
open scoped Classical
variable {n:ℕ} (G:CNF (Fin n)) (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3)
def program:Family 7:=PermissionBareWholeFile.program true width_
def address:=result (value (old G) (geo G small three).good (unused G small three) true)
def record:List Bool:=PermissionBareRecordTable.fields (width_.eval (env G)) (address G small three)
  (PermissionBarePortNumber.total (PermissionDiagonalOrder.total G) (holes G))
theorem named (p:Port (PermissionDiagonalOrder.total G) (holes G)):
    address G small three ((enumerated _ _ p).val)=addr (orient true (PermissionExposedNativeHost.layout G small three p)):=at_result _ _
theorem computed:
    view (rows 0 (PermissionBareLayoutFile.bank G) (program.rows (env G))) (PermissionExposedNativeHost.start.eval (env G))
      (PermissionExposedNativeHost.length_.eval (env G))=record G small three:=by
  let v:=env G;let g:=geo G small three;let K:=PermissionDiagonalOrder.total G;let F:=holes G
  have space:=PermissionExposedRawLayoutFile.fits_ G small three
  have bank:=(PermissionBareRecordState.ready G three space).1
  obtain ⟨k_,q,r,_,_⟩:=PermissionBareVacantProgram.fields G
  have checked_:=PermissionBareWholeFile.run_ true width_ v (PermissionBareRecordState.bank G) K F (es G)
    k_ q r (old G) g.slot g.good (unused G small three) bank (PermissionExposedNativeSlots.fits G small three)
    (names G small three) (unused_rank G small three) rfl (PermissionExposedNativeHostWidth.fits G three)
  change view (rows 0 (PermissionBareLayoutFile.bank G) (code.rows v++(PermissionBareWholeFile.table true width_).rows v)) _ _=_
  rw [rows_append];exact checked_
#print axioms computed
#print axioms named
end Paper7.GlobalParityReflectedRecords
end

