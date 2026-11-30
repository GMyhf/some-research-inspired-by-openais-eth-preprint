import Paper7.AlgebraPermissionJetProductFile

/-! A fixed physical template prints the entire full-product file
from the public dimensions and the actual base addresses. -/
namespace Paper7.PermissionJetProductPrint
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionCoordinateAccumulate PermissionCoordinateSweep PermissionCoordinateBlocks
  PermissionCoordinateGrid PermissionCoordinatePrinter PermissionJetProductCell PermissionJetProductFile

theorem schedule (w ell e a b t d q k:ℕ):
    let s:=scratch w d ell e
    let f:=sources w e a b t q k
    program w s f (PermissionCoordinateGrid.grid e q)=zeroRows w s++(List.range (q+1)).flatMap
      (fun r=>(List.range e).flatMap (fun i=>(List.range e).flatMap
        (fun j=>block w f (spot w s (keyIndex e (r,i,j))) (r,i,j)))):=by
  dsimp only;unfold program PermissionCoordinateGrid.grid
  rw [blocks _ _ _ _ _ (e*e) (slice_len e)]
  congr 1;apply congrArg (fun f=>(List.range (q+1)).flatMap f);funext r
  unfold PermissionCoordinateGrid.slice;rw [blocks _ _ _ _ _ e (row_len e r)]
  apply congrArg (fun f=>(List.range e).flatMap f);funext i
  unfold row;rw [PermissionCoordinateBlocks.repeated]
  apply congrArg (fun f=>(List.range e).flatMap f);funext j
  rw [chain,chain];unfold keyIndex;congr 2;ring

def slotT (w a e r k:Term h):Term h:=a.plus (w.times ((r.times e).plus k))
def coefT (w t e i j k:Term h):Term h:=t.plus (w.times (((((i.times e).plus j).times e)).plus k))
def scratchT (w d ell e:Term h):Term h:=d.plus (w.times (ell.times e))
def accumulateT (w ell e a b t d q k r i j:Term h):Family h:=
  stepT w (slotT w a e r i) (slotT w b e (q.minus r) j) (coefT w t e i j k) (spotT w (scratchT w d ell e) (keyT e r i j))
def colT (w ell e a b t d q k r i:Term h):Family h:=
  .each e (accumulateT w.up ell.up e.up a.up b.up t.up d.up q.up k.up r.up i.up (.var (Fin.last h)))
def planeT (w ell e a b t d q k r:Term h):Family h:=
  .each e (colT w.up ell.up e.up a.up b.up t.up d.up q.up k.up r.up (.var (Fin.last h)))
def outputT (w ell e a b t d q k:Term h):Family h:=
  let s:=scratchT w d ell e
  let acc:=spotT w s ((q.plus (.constant 1)).times (e.times e))
  .seq (.seq (zeroTemplate w s) (.each (q.plus (.constant 1))
    (planeT w.up ell.up e.up a.up b.up t.up d.up q.up k.up (.var (Fin.last h))))) (copyTemplate w acc (slotT w d e q k))
def degreeT (w ell e a b t d q:Term h):Family h:=
  .each e (outputT w.up ell.up e.up a.up b.up t.up d.up q.up (.var (Fin.last h)))
def fullT (w ell e a b t d:Term h):Family h:=
  .each ell (degreeT w.up ell.up e.up a.up b.up t.up d.up (.var (Fin.last h)))

theorem accumulated (w ell e a b t d q k r i j:Term h) (v:Fin h→ℕ):
    (accumulateT w ell e a b t d q k r i j).rows v=
    block (w.eval v) (sources (w.eval v) (e.eval v) (a.eval v) (b.eval v) (t.eval v) (q.eval v) (k.eval v))
      (spot (w.eval v) (scratch (w.eval v) (d.eval v) (ell.eval v) (e.eval v)) (keyIndex (e.eval v) (r.eval v,i.eval v,j.eval v)))
      (r.eval v,i.eval v,j.eval v):=by
  simp only [accumulateT,PermissionCoordinateAccumulate.term,spotT,scratchT,slotT,coefT,keyT,strideT,
    Term.times_value,Term.plus,Term.minus,Term.eval,Bin.eval];rfl

theorem output (w ell e a b t d q k:Term h) (v:Fin h→ℕ):
    (outputT w ell e a b t d q k).rows v=cellCode (w.eval v) (ell.eval v) (e.eval v)
      (a.eval v) (b.eval v) (t.eval v) (d.eval v) (q.eval v) (k.eval v):=by
  dsimp only [cellCode];rw [schedule]
  simp only [outputT,planeT,colT,Family.rows,zero_template,accumulated,copy_template,spotT,scratchT,slotT,
    strideT,Term.times_value,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,slot,scratch,spot,PermissionCoordinateAccumulate.stride]

theorem printed (w ell e a b t d:Term h) (v:Fin h→ℕ):
    (fullT w ell e a b t d).rows v=full (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (b.eval v) (t.eval v) (d.eval v):=by
  rw [rectangular]
  simp only [fullT,degreeT,Family.rows,output,Term.lifted,Term.eval,extend,Fin.lastCases_last]

#print axioms output
#print axioms printed
end Paper7.PermissionJetProductPrint
