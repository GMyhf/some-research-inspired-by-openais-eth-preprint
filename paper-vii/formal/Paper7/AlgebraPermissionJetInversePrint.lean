import Paper7.AlgebraPermissionJetInverseLoop

/-! Fixed nested counter templates generate all addresses and rows
of the two powering blocks and four Newton blocks just proved. -/
namespace Paper7.PermissionJetInversePrint
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter PermissionJetSeedRound
  PermissionJetInverseLoop
def sizeT (w ell e:Term h):Term h:=w.times (ell.times e)
def nextT (w ell e d:Term h):Term h:=d.plus (sizeT w ell e)
def posT (newton:Bool) (w ell e d i:Term h):Term h:=d.plus ((sizeT w ell e).times ((Term.constant (jump newton)).times i))
def blockT (newton:Bool) (w ell e a t d:Term h):Family h:=
  let p:=nextT w ell e d;let q:=nextT w ell e p;let r:=nextT w ell e q;let s:=nextT w ell e r
  if newton then .seq (PermissionJetProductPrint.fullT w ell e a d t p) (.seq (PermissionJetProductPrint.fullT w ell e d p t q)
    (.seq (PermissionJetLinearPrint.fullT true w (ell.times e) d d r) (PermissionJetLinearPrint.fullT false w (ell.times e) r q s)))
  else .seq (PermissionJetProductPrint.fullT w ell e d a t p) (PermissionJetProductPrint.fullT w ell e p p t q)
def fileT (newton:Bool) (w ell e a t d count:Term h):Family h:=
  .each count (blockT newton w.up ell.up e.up a.up t.up (posT newton w.up ell.up e.up d.up (.var (Fin.last h))))

theorem block_rows (newton:Bool) (w ell e a t d:Term h) (v:Fin h→ℕ):
    (blockT newton w ell e a t d).rows v=block newton (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (t.eval v) (d.eval v):=by
  cases newton
  · simp only [blockT,PermissionJetInverseLoop.block,PermissionJetSeedRound.stage,Bool.false_eq_true,if_false,Family.rows,PermissionJetProductPrint.printed,
      nextT,sizeT,next,size,Term.times_value,Term.plus,Term.eval,Bin.eval]
  · simp only [blockT,PermissionJetInverseLoop.block,PermissionJetNewtonRound.stage,if_true,Family.rows,PermissionJetProductPrint.printed,
      PermissionJetLinearPrint.printed,nextT,sizeT,next,size,Term.times_value,Term.plus,Term.eval,Bin.eval]

theorem file_rows (newton:Bool) (w ell e a t d count:Term h) (v:Fin h→ℕ):
    (fileT newton w ell e a t d count).rows v=file newton (w.eval v) (ell.eval v) (e.eval v)
      (a.eval v) (t.eval v) (d.eval v) (count.eval v):=by
  simp only [fileT,Family.rows,block_rows,posT,sizeT,Term.lifted,Term.plus,Term.times_value,Term.eval,Bin.eval,extend,Fin.lastCases_last,file,pos,size]

#print axioms file_rows
end Paper7.PermissionJetInversePrint
