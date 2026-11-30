import Paper7.NativeJetIntegerSource

/-! All signed-integer source scans, growing coordinate additions,
unit/zero construction and final sign selection share one fixed template. -/
namespace Paper7.NativeJetInteger
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter NativeJetBinaryPower

def stageT (w ell e unit flag d : Term k):Family k:=
  let p:=nextT w ell e d;let q:=nextT w ell e p;let r:=nextT w ell e q
  .seq (.seq (PermissionJetLinearPrint.fullT true w (ell.times e) d d p)
    (PermissionJetLinearPrint.fullT true w (ell.times e) p unit q)) (muxTemplate (sizeT w ell e) q p flag r)
def fileT (w ell e unit flag d count : Term k):Family k:=
  .each count (stageT w.up ell.up e.up unit.up (flag.up.plus (.var (Fin.last k)))
    (posT w.up ell.up e.up d.up (.var (Fin.last k))))
def finishT (w ell e flag d : Term k):Family k:=
  let p:=nextT w ell e d;let q:=nextT w ell e p;let r:=nextT w ell e q
  .seq (.seq (PermissionJetLinearPrint.fullT false w (ell.times e) d d p)
    (PermissionJetLinearPrint.fullT false w (ell.times e) p d q)) (muxTemplate (sizeT w ell e) q d flag r)
def unitT (w h : Term k):Term k:=(h.plus (.constant 1)).plus w
def startT (w ell e h : Term k):Term k:=(unitT w h).plus (sizeT w ell e)
def prepareT (w ell e h : Term k):Family k:=
  .seq (PermissionJetSeedFile.fullT w (ell.times e) (h.plus (.constant 1)) (unitT w h))
    (PermissionJetLinearPrint.fullT false w (ell.times e) (unitT w h) (unitT w h) (startT w ell e h))
def allT (w ell n h : Term k):Family k:=
  let e:=n.plus (.constant 1);let u:=unitT w h;let d:=startT w ell e h
  .seq (.seq (prepareT w ell e h) (fileT w ell e u (.constant 1) d h))
    (finishT w ell e (.constant 0) (posT w ell e d h))

theorem stage_rows (w ell e unit flag d : Term k) (v : Fin k→ℕ):
    (stageT w ell e unit flag d).rows v=stage (w.eval v) (ell.eval v) (e.eval v) (unit.eval v) (flag.eval v) (d.eval v):=by
  simp only [stageT,Family.rows,PermissionJetLinearPrint.printed,mux_template,nextT,sizeT,next,size,
    Term.plus,Term.eval,Bin.eval,Term.times_value,stage]

theorem file_rows (w ell e unit flag d count : Term k) (v : Fin k→ℕ):
    (fileT w ell e unit flag d count).rows v=
      file (w.eval v) (ell.eval v) (e.eval v) (unit.eval v) (flag.eval v) (d.eval v) (count.eval v):=by
  simp only [fileT,Family.rows,stage_rows,posT,sizeT,Term.lifted,Term.plus,Term.times_value,Term.eval,Bin.eval,
    extend,Fin.lastCases_last,file,pos,size]

theorem finish_rows (w ell e flag d : Term k) (v : Fin k→ℕ):
    (finishT w ell e flag d).rows v=finish (w.eval v) (ell.eval v) (e.eval v) (flag.eval v) (d.eval v):=by
  simp only [finishT,Family.rows,PermissionJetLinearPrint.printed,mux_template,nextT,sizeT,next,size,
    Term.plus,Term.eval,Bin.eval,Term.times_value,finish]

theorem prepare_rows (w ell e h : Term k) (v : Fin k→ℕ):
    (prepareT w ell e h).rows v=prepare (w.eval v) (ell.eval v) (e.eval v) (h.eval v):=by
  simp only [prepareT,Family.rows,PermissionJetSeedFile.printed,PermissionJetLinearPrint.printed,
    unitT,startT,sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,prepare,unitBase,startBase,size]

@[irreducible] def machineFamily:Family 4:=allT (.var 0) (.var 1) (.var 2) (.var 3)

theorem printed (v : Fin 4→ℕ):machineFamily.rows v=code_ (v 0) (v 1) (v 2+1) (v 3):=by
  rw [machineFamily]
  simp only [allT,Family.rows,prepare_rows,file_rows,finish_rows,unitT,startT,sizeT,unitBase,startBase,size,
    Term.plus,Term.times_value,Term.eval,Bin.eval,posT,pos,code_]

#print axioms printed
end Paper7.NativeJetInteger
