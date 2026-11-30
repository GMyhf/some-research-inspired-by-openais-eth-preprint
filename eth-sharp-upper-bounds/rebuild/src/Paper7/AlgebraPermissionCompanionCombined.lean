import Paper7.AlgebraPermissionCompanionSource

/-! The complete native constructor and evaluator are composed in one
fixed counter template; the tape is never replaced between the two. -/
namespace Paper7.PermissionCompanionCombined
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  PermissionCompanionCell PermissionCompanionLayout PermissionCompanionPrint PermissionCompanionTable
  PermissionCompanionSource PermissionCoordinateGrid PermissionCoordinatePrinter PermissionCoordinateMachine
def scatterCode (w n u z:ℕ):=PermissionCompanionScatter.copy w u ((n+1)*(n+1)*(n+1)) (PermissionCompanionTable.pick w n z)

theorem enumerate (w n u z:ℕ):scatterCode w n u z=
    let e:=n+1
    (List.range e).flatMap (fun i=>(List.range e).flatMap (fun j=>(List.range e).flatMap
      (fun k=>copyRows w (output w z ((i+j)*e+k)) (u+w*((i*e+j)*e+k))))):=by
  let e:=n+1
  change (List.range (e*e*e)).flatMap (fun t=>copyRows w (PermissionCompanionTable.pick w n z t) (u+w*t))=_
  rw [←rect (e*e) e,List.flatMap_assoc,←rect e e,List.flatMap_assoc]
  apply list_eq;intro i _
  rw [List.flatMap_map];apply list_eq;intro j hj
  rw [List.flatMap_map];apply list_eq;intro k hk
  change copyRows w (PermissionCompanionTable.pick w n z ((i*e+j)*e+k)) _=_
  rw [pick_at _ _ _ _ _ _ (List.mem_range.mp hj) (List.mem_range.mp hk)]

def copyT (w e u z i j k:Term h):Family h:=
  let dest:=u.plus (w.times (((((i.times e).plus j).times e)).plus k))
  let src:=outputT w z (((i.plus j).times e).plus k)
  copyTemplate w src dest
def colT (w e u z i j:Term h):Family h:=.each e (copyT w.up e.up u.up z.up i.up j.up (.var (Fin.last h)))
def planeT (w e u z i:Term h):Family h:=.each e (colT w.up e.up u.up z.up i.up (.var (Fin.last h)))
def scatterT (w e u z:Term h):Family h:=.each e (planeT w.up e.up u.up z.up (.var (Fin.last h)))
def tableStartT (w ell e:Term h):Term h:=w.times ((Term.constant 2).times (ell.times e))
def allT (w ell n q k:Term h):Family h:=
  let e:=n.plus (.constant 1)
  let u:=tableStartT w ell e
  let z:=bankT w ell e
  .seq (tableT w n u z ((Term.constant 2).times e)) (.seq (scatterT w e u z) (gridT w ell e q k))

theorem scatter (w n u z:Term h) (v:Fin h→ℕ):
    (scatterT w (n.plus (.constant 1)) u z).rows v=scatterCode (w.eval v) (n.eval v) (u.eval v) (z.eval v):=by
  rw [enumerate]
  simp only [scatterT,planeT,colT,copyT,Family.rows,copy_template,outputT,baseT,midT,outT,gapT,acc_term,Term.lifted,Term.plus,Term.eval,
    Bin.eval,Term.times_value,extend,Fin.lastCases_last,output,PermissionCompanionCell.result,base,middle,gap]

theorem program (w ell n q k:Term h) (v:Fin h→ℕ):(allT w ell n q k).rows v=
    fullRows (w.eval v) (ell.eval v) (n.eval v) (q.eval v) (k.eval v):=by
  dsimp only [allT,Family.rows]
  rw [printed_table,scatter,PermissionCoordinatePrinter.grid]
  simp only [tableStartT,bankT,Term.plus,Term.eval,Bin.eval,
    Term.times_value,fullRows,tableRows,scatterCode,start,bank,List.append_assoc]

@[irreducible] def machineFamily:Family 5:=allT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem actual (v:Fin 5→ℕ):machineFamily.rows v=fullRows (v 0) (v 1) (v 2) (v 3) (v 4):=by rw [machineFamily,program];rfl

#print axioms enumerate
#print axioms actual
end Paper7.PermissionCompanionCombined
