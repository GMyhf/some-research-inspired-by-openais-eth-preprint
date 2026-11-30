import Paper7.AlgebraPermissionExposedNativeHostWidth
import Paper7.AlgebraPermissionExposedHostData

/-! The complete nonreflected host emitted for an original source is
the actual bijection from its old, reserved, and vacant endpoints to
physical seats. Both endpoints of each component use the same row ID. -/
namespace Paper7.PermissionExposedNativeHost
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedGeometry
  SourceSeats ExposureSeats PermissionExposedNativeSlots PermissionExposedRawLayoutFile
  PermissionExposedNativeHostWidth PermissionBarePortNumber PermissionBarePortSource
  PermissionBareSegmentAddress PermissionBarePortLookup PermissionBareVacantProgram PermissionBareLayoutContinuation
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary
open scoped Classical
variable {n:ℕ} (G:CNF (Fin n))

def program:Family 7:=PermissionBareWholeFile.program false width_
def start:Term 7:=PermissionBareVacantProgram.top
def length_:Term 7:=PermissionBareWholeFile.length width_

noncomputable def layout (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3):
    Port (PermissionDiagonalOrder.total G) (holes G)≃Seat (k G+2) 64 (b G):=
  (rename_ (old G) (unused G small three)).trans (positions (geo G small three).slot (geo G small three).good)
noncomputable def address (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3):ℕ→ℕ:=
  result (fun z=>addr (layout G small three z))
noncomputable def record (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3):List Bool:=
  PermissionBareRecordTable.fields (width_.eval (env G)) (address G small three)
    (PermissionBarePortNumber.total (PermissionDiagonalOrder.total G) (holes G))
theorem named (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3)
    (p:Port (PermissionDiagonalOrder.total G) (holes G)):
    address G small three ((enumerated _ _ p).val)=addr (layout G small three p):=at_result _ _

theorem computed (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3):
    view (rows 0 (PermissionBareLayoutFile.bank G) (program.rows (env G))) (start.eval (env G)) (length_.eval (env G))=
      record G small three:=by
  let v:=env G;let g:=geo G small three;let K:=PermissionDiagonalOrder.total G;let F:=holes G
  have space:=PermissionExposedRawLayoutFile.fits_ G small three
  have bank:=(PermissionBareRecordState.ready G three space).1
  obtain ⟨k_,q,r,_,_⟩:=PermissionBareVacantProgram.fields G
  have checked_:=PermissionBareWholeFile.run_ false width_ v (PermissionBareRecordState.bank G) K F (es G)
    k_ q r (old G) g.slot g.good (unused G small three) bank (PermissionExposedNativeSlots.fits G small three)
    (names G small three) (unused_rank G small three) rfl (PermissionExposedNativeHostWidth.fits G three)
  change view (rows 0 (PermissionBareLayoutFile.bank G) (code.rows v++(PermissionBareWholeFile.table false width_).rows v)) _ _=_
  rw [rows_append];exact checked_

#print axioms computed
#print axioms named
end Paper7.PermissionExposedNativeHost
