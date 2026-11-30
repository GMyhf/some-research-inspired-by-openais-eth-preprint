import Paper7.AlgebraPermissionJetInverseRows
import Paper7.AlgebraPermissionJetInversePrint

/-! The immutable machine prints its complete original inverse file,
including generation of the multiplication constants from the input
monic polynomial. Its only public parameters are w, ell, and e-1. -/
namespace Paper7.PermissionJetInverseCombined
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionJetInversePrint PermissionJetInverseSource PermissionJetInverseRows
def tableT (w ell e:Term h):Term h:=sizeT w ell e
def zeroT (w ell e:Term h):Term h:=(tableT w ell e).plus (w.times ((e.times e).times e))
def unitT (w ell e:Term h):Term h:=(zeroT w ell e).plus w
def frontT (w ell n:Term h):Family h:=
  let e:=n.plus (.constant 1);let t:=tableT w ell e;let z:=zeroT w ell e
  .seq (.seq (PermissionCompanionPrint.tableT w n t z ((Term.constant 2).times e))
    (PermissionCompanionCombined.scatterT w e t z)) (PermissionJetSeedFile.fullT w (ell.times e) z (unitT w ell e))
def allT (w ell n:Term h):Family h:=
  let e:=n.plus (.constant 1);let t:=tableT w ell e;let d:=unitT w ell e;let mid:=posT false w ell e d n
  .seq (frontT w ell n) (.seq (fileT false w ell e (.constant 0) t d n) (fileT true w ell e (.constant 0) t mid (w.plus ell)))

theorem front (w ell n:Term h) (v:Fin h→ℕ):(frontT w ell n).rows v=prepare (w.eval v) (ell.eval v) (n.eval v):=by
  dsimp only [frontT,Family.rows]
  rw [PermissionCompanionPrint.printed_table,PermissionCompanionCombined.scatter,PermissionJetSeedFile.printed]
  simp only [
    unitT,zeroT,tableT,sizeT,Term.times_value,Term.plus,Term.eval,Bin.eval,
    prepare,PermissionCompanionTable.tableRows,PermissionCompanionCombined.scatterCode,unitBase,zeroBase,tableBase,PermissionJetSeedRound.size]
theorem complete (w ell n:Term h) (v:Fin h→ℕ):(allT w ell n).rows v=code_ (w.eval v) (ell.eval v) (n.eval v):=by
  simp only [allT,Family.rows,front,file_rows,posT,unitT,zeroT,tableT,sizeT,Term.times_value,Term.plus,Term.eval,Bin.eval,
    code_,middle,PermissionJetInverseLoop.pos,unitBase,zeroBase,tableBase,PermissionJetSeedRound.size]
@[irreducible] def machineFamily:Family 3:=allT (.var 0) (.var 1) (.var 2)
theorem actual (v:Fin 3→ℕ):machineFamily.rows v=code_ (v 0) (v 1) (v 2):=by rw [machineFamily,complete];rfl
#print axioms actual
end Paper7.PermissionJetInverseCombined
