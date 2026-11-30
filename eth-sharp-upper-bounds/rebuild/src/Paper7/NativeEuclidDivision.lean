import Paper7.AlgebraPermissionEuclideanSweep
import Paper7.NativeWordNonzero
import Paper7.NativeGuardWindow

namespace Paper7.NativeEuclidDivision
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def quotient (w d:Term h):Term h:=PermissionDivisionPrinter.qT w d w

theorem qposition (w d:Term h) (v:Fin h→ℕ):
    (quotient w d).eval v=PermissionDivisionSweep.qslot (w.eval v) (d.eval v) (w.eval v):=by
  simp only [quotient,PermissionDivisionPrinter.qT,PermissionDivisionPrinter.quoT,PermissionDivisionPrinter.tempT,
    PermissionDivisionPrinter.subT,PermissionDivisionPrinter.selT,PermissionDivisionPrinter.baseT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,PermissionDivisionSweep.qslot,
    PermissionDivisionPhase.quo,PermissionDivisionPhase.temp,PermissionDivisionPhase.sub,
    PermissionDivisionPhase.sel,PermissionDivisionSelect.dest,PermissionDivisionSweep.base,
    PermissionDivisionPhase.stride]

theorem both (w a b d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (pos:0<y) (xw:x<2^w.eval v) (yw:y<2^w.eval v)
    (af:a.eval v+w.eval v≤d.eval v) (bf:b.eval v+w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (by_:view m (b.eval v) (w.eval v)=BitStream.low (w.eval v) y []):
    let out:=rows 0 m ((PermissionDivisionPrinter.emitter w a b d).rows v)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧
      view out ((quotient w d).eval v) (w.eval v)=BitStream.low (w.eval v) (x/y) [] ∧
      view out ((PermissionEuclideanSweep.output w d).eval v) (w.eval v)=BitStream.low (w.eval v) (x%y) []:=by
  rw [PermissionDivisionPrinter.printed,qposition,PermissionEuclideanSweep.position]
  exact PermissionDivisionSweep.run_value _ _ _ _ x y m pos xw yw af bf ax by_

theorem qlater (w d:Term h) (v:Fin h→ℕ):d.eval v≤(quotient w d).eval v:=by
  simp only [quotient,PermissionDivisionPrinter.qT,PermissionDivisionPrinter.quoT,PermissionDivisionPrinter.tempT,
    PermissionDivisionPrinter.subT,PermissionDivisionPrinter.selT,PermissionDivisionPrinter.baseT,
    Term.plus,Term.times_value,Term.eval,Bin.eval]
  omega

end Paper7.NativeEuclidDivision
#print axioms Paper7.NativeEuclidDivision.both
