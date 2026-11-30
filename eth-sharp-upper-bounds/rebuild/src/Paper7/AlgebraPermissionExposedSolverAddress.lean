import Paper7.AlgebraPermissionTransferPublicFile

/-! The ordinary postprocessor recomputes the actual output address
and precision from h and the internally enumerated column count.
These parameter terms let the successor read the result directly
from the same RAM. -/
namespace Paper7.PermissionExposedSolverAddress
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open PermissionTransferPublicSchedule PermissionTransferGeneratedTables PermissionGaussianCapacity

def kT (h c:Term d):=PermissionGaussianMachine.precT c (bitsT h)
def wT (h c:Term d):=(kT h c).plus (.constant 1)
def workT (h c:Term d):=let w:=wT h c;let r:=nrowsT h;let one:=(w.times r).plus (.constant 1)
  ((one.plus w).plus (w.times (r.times c))).plus (w.times c)
def outT (h c:Term d):=let k:=kT h c;let w:=wT h c;let base:=workT h c
  let bank:=base.plus (w.times (c.plus (.constant 1)));let total:=bank.plus (w.times (nrowsT h))
  PermissionGaussianWordDivide.resT k (total.plus w)

theorem div_address (k t:Term d) (v:Fin d→ℕ):
    (PermissionGaussianWordDivide.resT k t).eval v=PermissionGaussianWordDivide.result (k.eval v) (t.eval v):=by
  simp only [PermissionGaussianWordDivide.resT,PermissionGaussianDivideCore.outT,PermissionGaussianDivideCore.flagT,
    PermissionGaussianNegate.oT,PermissionGaussianNegate.endT,PermissionGaussianNegate.mT,PermissionDivisionPrinter.baseT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,PermissionGaussianWordDivide.result,PermissionGaussianDivideCore.out,
    PermissionGaussianNegate.out,PermissionGaussianNegate.end_,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch,
    PermissionGaussianDivideCore.flag,PermissionDivisionSweep.base,PermissionDivisionPhase.stride]

theorem width (h c:Term d) (v:Fin d→ℕ) (cols:c.eval v=PermissionTransferTables.ncol (h.eval v)):
    (wT h c).eval v=w_ (h.eval v):=by
  simp only [wT,kT,PermissionGaussianMachine.precT,bits_eval,Term.plus,Term.times_value,Term.eval,Bin.eval,cols,w_,precision,work,PermissionGaussianPhysicalCells.bits]

theorem address (h c:Term d) (v:Fin d→ℕ) (cols:c.eval v=PermissionTransferTables.ncol (h.eval v)):
    (outT h c).eval v=output (h.eval v):=by
  have k:(kT h c).eval v=precision (PermissionTransferTables.ncol (h.eval v)) (PermissionTransferReadBudget.bits (h.eval v)):=by
    have z:=width h c v cols;change (kT h c).eval v+1=_+1 at z;omega
  simp only [outT,div_address,workT,width h c v cols,k,Term.plus,Term.times_value,Term.eval,Bin.eval,size_eval,cols,
    output,PermissionTransferCombined.answer,PermissionTransferCombined.total,PermissionTransferCombined.bank,
    work_,vector_,matrix_,one_,marker,w_]

#print axioms address
end Paper7.PermissionExposedSolverAddress
