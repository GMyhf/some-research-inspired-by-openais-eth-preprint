import Paper7.AlgebraPermissionExposedResponseSource

/-! After physical expansion of the unpadded return stream, the same
formula and observations enter the exact solver, including all empty
cases in which no oracle answered. -/
namespace Paper7.PermissionExposedResponseAnswer
open DefinitionalCNF CNFCloning PermissionExposedNamedIncidence PermissionExposedGeometry PermissionExposedResponseSource
  PermissionTransferRank PermissionTransferTables NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)
noncomputable def payload (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):List Bool:=
  PermissionExposedRawPostCore.preBytes F++PermissionExposedRawGrid.blocks (S F p P dt) (nrow h) (answers F geo full j p P dt)
theorem value (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀c∈F,c.length≤3)
    (geo:∀u:Sample h,Geometry (core F u)) (full:Sample h→Bool) (j p P dt:ℕ):
    let v:=PermissionExposedRawPostFile.dim F p P dt;let m:=memory (payload F geo full j p P dt)
    view (rows 0 m (PermissionExposedEarlyMachine.program.rows v)) (PermissionExposedEarlyMachine.dest.eval v) (n+1)=
      BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  by_cases no:early F
  · exact PermissionExposedEarlyExtension.actual F three p P dt _ no (direct F _)
  · have yes:answers F geo full j p P dt=PermissionExposedNamedReply.replies F geo full j p P dt:=funext (fun _=>if_neg no)
    have actual:payload F geo full j p P dt=PermissionExposedEarlySource.data F geo full j p P dt:=by
      rw [payload,yes,PermissionExposedEarlySource.data,if_neg (show ¬(h=0 ∨ []∈F) from no)];rfl
    dsimp only;rw [actual];exact PermissionExposedEarlyMachine.reached F small three geo full j p P dt
#print axioms value
end Paper7.PermissionExposedResponseAnswer
