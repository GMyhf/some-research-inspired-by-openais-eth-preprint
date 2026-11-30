import Paper7.AlgebraPermissionDivisionPrinter
import Paper7.NativeBinaryWords

/-! The full unsigned Euclidean remainder lies at a known polynomial
address of the same machine that read the two operand words. -/
namespace Paper7.PermissionEuclideanSweep
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionDivisionSweep PermissionDivisionPhase
def output (w base:Term k):=PermissionDivisionPrinter.rT w base w
def stop (w base:Term k):=(output w base).plus w
theorem position (w base:Term k) (v:Fin k→ℕ):
    (output w base).eval v=rslot (w.eval v) (base.eval v) (w.eval v):=by
  simp only [output,PermissionDivisionPrinter.rT,PermissionDivisionPrinter.remT,PermissionDivisionPrinter.subT,
    PermissionDivisionPrinter.selT,PermissionDivisionPrinter.baseT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    rslot,rem,sub,sel,PermissionDivisionSelect.dest,PermissionDivisionSweep.base,PermissionDivisionPhase.stride]

theorem later (w base:Term k) (v:Fin k→ℕ):base.eval v≤(output w base).eval v:=by
  rw [position];simp only [rslot,rem,sub,sel,PermissionDivisionSelect.dest,PermissionDivisionSweep.base];omega

theorem computed (w a b base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (pos:0<y) (xw:x<2^(w.eval v)) (yw:y<2^(w.eval v))
    (af:a.eval v+w.eval v≤base.eval v) (bf:b.eval v+w.eval v≤base.eval v)
    (av:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (bv:view m (b.eval v) (w.eval v)=BitStream.low (w.eval v) y []):
    let t:=rows 0 m ((PermissionDivisionPrinter.emitter w a b base).rows v)
    (∀i:ℕ,i<base.eval v → t i=m i) ∧ view t ((output w base).eval v) (w.eval v)=BitStream.low (w.eval v) (x%y) []:=by
  have run:=run_value _ _ _ _ x y m pos xw yw af bf av bv
  dsimp only;rw [PermissionDivisionPrinter.printed,position];exact ⟨run.1,run.2.2⟩

#print axioms computed
end Paper7.PermissionEuclideanSweep
