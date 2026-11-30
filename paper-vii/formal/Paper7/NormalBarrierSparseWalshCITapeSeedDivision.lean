import Paper7.NormalBarrierSparseWalshCITapeSeedPower
import Paper7.AlgebraPermissionDivisionMachine
import Paper7.NativeBinaryGeometrySplit
import Paper7.MainUniformLabelNumbers

/-! Fixed-width Euclidean division of two positive-width unsigned
files returns real quotient and remainder words. GUV column exponents
have polynomial bit length even though their integer values can be
exponential; none of their numerical values is written in unary. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier QuotientRecovery NativeDfsControl NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform MainUniform.Numbers

def uint (w n:ℕ):=BitStream.low w n []
def little_ {α:Type} (s:α→Word) (w n:α→ℕ) (fits:∀p,n p<2^w p) (W:N s w) (V:N s n):
    Computes s (fun p=>uint (w p) (n p)) := by
  let header:=fun p=>Files.pair (tally (w p)) (tally (n p))
  exact ((W.both V).then_ (Hermite.little header w n fits (copy header).first (copy header).second).computes).congr
    (fun p=>NativeBinary.encode_cast (w p) (n p))

structure Divide where
  w:ℕ
  x:ℕ
  y:ℕ
  yp:0<y
  fitx:x<2^w
  fity:y<2^w
def divsrc (p:Divide) := rawSource (by decide:1≤252) (PermissionDivisionMachine.params p.w) (PermissionDivisionMachine.data_ p.w p.x p.y)
def addressD (r:Bool) : Term 1 :=
  let w:Term 1:=.var 0
  let d:Term 1:=(Term.constant 2).times w
  if r then PermissionDivisionPrinter.rT w d w else PermissionDivisionPrinter.qT w d w
def resultD (r:Bool) (p:Divide) := uint p.w (if r then p.x%p.y else p.x/p.y)

theorem division_file (r:Bool) : Prints divsrc (resultD r) := by
  obtain ⟨D,o,f,A,e,exec,report⟩:=PermissionExposedSliceFile.ordinary PermissionDivisionMachine.family
    (by decide:1≤252) (addressD r) (.var 0)
  apply (copy divsrc).raw exec;intro p
  let v:=PermissionDivisionMachine.params p.w
  let ys:=PermissionDivisionMachine.data_ p.w p.x p.y
  obtain ⟨left,right⟩:=PermissionDivisionMachine.source p.w p.x p.y
  have out:=PermissionDivisionSweep.run_value p.w 0 p.w (2*p.w) p.x p.y (memory ys) p.yp p.fitx p.fity
    (by omega) (by omega) left right
  apply (report v ys).trans
  rw [show PermissionDivisionMachine.family.rows v=PermissionDivisionSweep.rows_ p.w 0 p.w (2*p.w) from PermissionDivisionMachine.actual p.w]
  cases r with
  | false=>
    apply Eq.trans _ out.2.1
    simp only [addressD,Bool.false_eq_true,if_false,PermissionDivisionPrinter.qT,PermissionDivisionPrinter.quoT,
      PermissionDivisionPrinter.tempT,PermissionDivisionPrinter.subT,PermissionDivisionPrinter.selT,PermissionDivisionPrinter.baseT,
      PermissionDivisionSweep.qslot,PermissionDivisionSweep.base,PermissionDivisionPhase.quo,PermissionDivisionPhase.temp,
      PermissionDivisionPhase.sub,PermissionDivisionPhase.sel,PermissionDivisionSelect.dest,PermissionDivisionPhase.stride,
      Term.times_value,Term.plus,Term.eval,Bin.eval,v,PermissionDivisionMachine.params]
  | true=>
    apply Eq.trans _ out.2.2
    simp only [addressD,if_true,PermissionDivisionPrinter.rT,PermissionDivisionPrinter.remT,
      PermissionDivisionPrinter.subT,PermissionDivisionPrinter.selT,PermissionDivisionPrinter.baseT,
      PermissionDivisionSweep.rslot,PermissionDivisionSweep.base,PermissionDivisionPhase.rem,PermissionDivisionPhase.sub,
      PermissionDivisionPhase.sel,PermissionDivisionSelect.dest,PermissionDivisionPhase.stride,
      Term.times_value,Term.plus,Term.eval,Bin.eval,v,PermissionDivisionMachine.params]

theorem divided {α:Type} (s:α→Word) (p:α→Divide)
    (width:N s (fun x=>(p x).w)) (a:Computes s (fun x=>uint (p x).w (p x).x))
    (b:Computes s (fun x=>uint (p x).w (p x).y)) (r:Bool) : Computes s (fun x=>resultD r (p x)) := by
  let ctx:=fun x=>Files.pair (tally (p x).w) (uint (p x).w (p x).x++uint (p x).w (p x).y)
  have card:Prints ctx (fun x=>tally (p x).w):=(copy ctx).first
  have data:Prints ctx (fun x=>uint (p x).w (p x).x++uint (p x).w (p x).y):=(copy ctx).second
  have raw:Prints ctx (divsrc∘p):=Files.frame ctx (by decide:1≤252) _ _ (fun _=>card) data
  exact (width.both (a.append b)).then_ (raw.then_ ((division_file r).reindex p)).computes

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.divided

