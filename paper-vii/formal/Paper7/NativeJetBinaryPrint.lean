import Paper7.NativeJetBinarySource
import Paper7.AlgebraPermissionJetInverseCombined

/-! A fixed counter template prints the complete original source
preparation and every binary powering row, with all runtime dimensions
and bit addresses obtained from the actual source parameters. -/
namespace Paper7.NativeJetBinaryPower
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def sizeT (w ell e : Term k):Term k:=w.times (ell.times e)
def nextT (w ell e d : Term k):Term k:=d.plus (sizeT w ell e)
def posT (w ell e d i : Term k):Term k:=d.plus (((Term.constant 5).times (sizeT w ell e)).times i)
def stageT (w ell e a t flag d : Term k):Family k:=
  let p:=nextT w ell e d;let q:=nextT w ell e p;let r:=nextT w ell e q
  .seq (.seq (PermissionJetProductPrint.fullT w ell e d d t p) (PermissionJetProductPrint.fullT w ell e p a t q))
    (muxTemplate (sizeT w ell e) q p flag r)
def fileT (w ell e a t flag d count : Term k):Family k:=
  .each count (stageT w.up ell.up e.up a.up t.up (flag.up.plus (.var (Fin.last k)))
    (posT w.up ell.up e.up d.up (.var (Fin.last k))))
def tableT (w ell e h : Term k):Term k:=h.plus (sizeT w ell e)
def zeroT (w ell e h : Term k):Term k:=(tableT w ell e h).plus (w.times ((e.times e).times e))
def unitT (w ell e h : Term k):Term k:=(zeroT w ell e h).plus w

def prepareT (w ell n h : Term k):Family k:=
  let e:=n.plus (.constant 1);let t:=tableT w ell e h;let z:=zeroT w ell e h
  .seq (.seq (PermissionCompanionPrint.tableT w n t z ((Term.constant 2).times e))
    (PermissionCompanionCombined.scatterT w e t z)) (PermissionJetSeedFile.fullT w (ell.times e) z (unitT w ell e h))
def allT (w ell n h : Term k):Family k:=
  let e:=n.plus (.constant 1)
  .seq (prepareT w ell n h) (fileT w ell e h (tableT w ell e h) (.constant 0) (unitT w ell e h) h)

theorem stage_rows (w ell e a t flag d : Term k) (v : Fin k→ℕ):
    (stageT w ell e a t flag d).rows v=
      stage (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (t.eval v) (flag.eval v) (d.eval v):=by
  simp only [stageT,Family.rows,PermissionJetProductPrint.printed,mux_template,nextT,sizeT,next,size,
    Term.plus,Term.eval,Bin.eval,Term.times_value,stage]

theorem file_rows (w ell e a t flag d count : Term k) (v : Fin k→ℕ):
    (fileT w ell e a t flag d count).rows v=
      file (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (t.eval v) (flag.eval v) (d.eval v) (count.eval v):=by
  simp only [fileT,Family.rows,stage_rows,posT,sizeT,Term.lifted,Term.plus,Term.times_value,Term.eval,Bin.eval,
    extend,Fin.lastCases_last,file,pos,size]

theorem prepare_rows (w ell n h : Term k) (v : Fin k→ℕ):
    (prepareT w ell n h).rows v=prepare (w.eval v) (ell.eval v) (n.eval v) (h.eval v):=by
  dsimp only [prepareT,Family.rows]
  rw [PermissionCompanionPrint.printed_table,PermissionCompanionCombined.scatter,PermissionJetSeedFile.printed]
  simp only [tableT,zeroT,unitT,sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,prepare,tableBase,
    zeroBase,unitBase,size,PermissionCompanionTable.tableRows,PermissionCompanionCombined.scatterCode]

@[irreducible] def machineFamily:Family 4:=allT (.var 0) (.var 1) (.var 2) (.var 3)

theorem printed (v : Fin 4→ℕ):
    machineFamily.rows v=prepare (v 0) (v 1) (v 2) (v 3)++
      file (v 0) (v 1) (v 2+1) (v 3) (tableBase (v 0) (v 1) (v 2+1) (v 3)) 0
        (unitBase (v 0) (v 1) (v 2+1) (v 3)) (v 3):=by
  rw [machineFamily]
  simp only [allT,Family.rows,prepare_rows,file_rows,tableT,unitT,zeroT,sizeT,tableBase,unitBase,zeroBase,size,
    Term.plus,Term.times_value,Term.eval,Bin.eval]

#print axioms printed
end Paper7.NativeJetBinaryPower
