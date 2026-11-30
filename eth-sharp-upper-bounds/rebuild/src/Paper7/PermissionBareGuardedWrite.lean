import Paper7.NativeFamilyGuardTemplate
import Paper7.NativeFamilyMemory
import Paper7.PermissionBarePublicFormula
import Paper7.AlgebraPermissionExposedWriting

/-! An arbitrary previously verified bounded Boolean expression can
guard a whole field writer. Its compiled temporary cells lie above
every address of the actual guarded source program. -/
namespace Paper7.PermissionBareGuardedWrite
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionExposedPackingFormula
def gate_ (p:Formula d) (F:Family d) (live:Term d):Family d:=
  let flag:=NativeFamilyGuard.ceiling F live
  .seq (p.source flag) (NativeFamilyGuard.template F flag)

theorem effect (p:Formula d) (F:Family d) (live:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (safe:p.safe v (live.eval v)) (i:ℕ) (hi:i≤live.eval v):
    rows 0 m ((gate_ p F live).rows v) i=if p.value v m then rows 0 m (F.rows v) i else m i:=by
  let lim:=NativeFamilyGuard.ceiling F live;let Z:=lim.eval v
  have beyond:live.eval v<Z:=by change _<(NativeFamilyGuard.ceiling F live).eval v
                                simp only [NativeFamilyGuard.ceiling,Term.plus,Term.eval,Bin.eval];omega
  have below:i<(NativeFamilyGuard.ceiling F lim).eval v:=by
    simp only [NativeFamilyGuard.ceiling,Term.plus,Term.eval,Bin.eval];change i<_+(Z+1);omega
  let mid:=rows 0 m ((p.source lim).rows v)
  have flag:mid Z=p.value v m:=by
    change rows 0 m ((p.source lim).rows v) Z=_
    rw [p.compiled];exact (p.tree v).real m Z ((p.tree v).increase beyond.le safe)
  have kept:agree Z mid m:=by
    change agree Z (rows 0 m ((p.source lim).rows v)) m
    rw [p.compiled];exact unchanged m Z _ ((p.tree v).writes Z)
  have simulation:=NativeFamilyMemory.congr_below Z (F.rows v) mid m (NativeFamilyGuard.inside_ceiling F live v) kept
  change rows 0 m (_++_) i=_;rw [rows_append]
  have control:=NativeFamilyGuard.executed F lim v mid i below
  change _=if mid Z then _ else _ at control
  rw [flag,simulation i (hi.trans_lt beyond),kept i (hi.trans_lt beyond)] at control
  exact control

end Paper7.PermissionBareGuardedWrite
#print axioms Paper7.PermissionBareGuardedWrite.effect
