import Paper7.AlgebraPermissionCoordinateGrid

/-! Fixed counter templates print the rectangular scan directly from
the public width, jet length, dimension, output degree and output
basis coordinate. No address table or coefficient products are advice. -/
namespace Paper7.PermissionCoordinatePrinter
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter PermissionCoordinateGrid
  PermissionCoordinateAccumulate PermissionCoordinateSweep

def bankT (w ell e:Term h):Term h:=w.times ((((Term.constant 2).times (ell.times e)).plus ((e.times e).times e)))
def keyT (e r i j:Term h):Term h:=((((r.times e).plus i).times e).plus j)
def spotT (w d pos:Term h):Term h:=d.plus ((((Term.constant 3).times (strideT w)).times pos))
def xT (w e r i:Term h):Term h:=w.times ((r.times e).plus i)
def yT (w ell e r j:Term h):Term h:=w.times (((ell.times e).plus (r.times e)).plus j)
def coefT (w ell e i j k:Term h):Term h:=
  let slot:Term h:=((i.times e).plus j).times e
  w.times ((((Term.constant 2).times (ell.times e)).plus slot).plus k)
def cellT (w ell e q k r i j:Term h):Family h:=
  stepT w (xT w e r i) (yT w ell e (q.minus r) j) (coefT w ell e i j k) (spotT w (bankT w ell e) (keyT e r i j))
def rowT (w ell e q k r i:Term h):Family h:=.each e (cellT w.up ell.up e.up q.up k.up r.up i.up (.var (Fin.last h)))
def sliceT (w ell e q k r:Term h):Family h:=.each e (rowT w.up ell.up e.up q.up k.up r.up (.var (Fin.last h)))
def gridT (w ell e q k:Term h):Family h:=
  .seq (zeroTemplate w (bankT w ell e)) (.each (q.plus (.constant 1))
    (sliceT w.up ell.up e.up q.up k.up (.var (Fin.last h))))

theorem cell (w ell e q k r i j:Term h) (v:Fin h→ℕ):
    (cellT w ell e q k r i j).rows v=block (w.eval v) (addr (w.eval v) (ell.eval v) (e.eval v) (q.eval v) (k.eval v))
      (spot (w.eval v) (bank (w.eval v) (ell.eval v) (e.eval v)) (keyIndex (e.eval v) (r.eval v,i.eval v,j.eval v)))
      (r.eval v,i.eval v,j.eval v):=by
  simp only [cellT,PermissionCoordinateAccumulate.term,spotT,bankT,xT,yT,coefT,keyT,strideT,Term.times_value,Term.plus,Term.minus,Term.eval,Bin.eval]
  rfl

theorem grid (w ell e q k:Term h) (v:Fin h→ℕ):(gridT w ell e q k).rows v=
    code_ (w.eval v) (ell.eval v) (e.eval v) (q.eval v) (k.eval v):=by
  rw [schedule]
  simp only [gridT,sliceT,rowT,Family.rows,zero_template,cell,Term.plus,Term.eval,Bin.eval,Term.lifted,
    extend,Fin.lastCases_last,bankT,Term.times_value,bank]

@[irreducible] def executor:Family 5:=gridT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem actual (v:Fin 5→ℕ):executor.rows v=code_ (v 0) (v 1) (v 2) (v 3) (v 4):=by rw [executor,grid];rfl

#print axioms grid
#print axioms actual
end Paper7.PermissionCoordinatePrinter
