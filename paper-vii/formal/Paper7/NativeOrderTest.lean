import Paper7.NativePublicDivision
import Paper7.NativeWordNaturalPower

namespace Paper7.NativeOrderTest
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def divisorAt (w dst:Term h):Term h:=dst.plus w
def resultAt (w dst:Term h):Term h:=NativePublicDivision.flagAt w (divisorAt w dst)
def program (w k r n dst:Term h):Family h:=
  .seq (NativeWordNaturalPower.program w k n dst (divisorAt w dst))
    (NativePublicDivision.test w r (.constant 1) dst (divisorAt w dst))

theorem tested (w k r n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (rp:0<r.eval v) (rf:r.eval v<2^w.eval v)
    (powerFit:N^k.eval v<2^w.eval v) (nf:n.eval v+w.eval v≤dst.eval v)
    (raw:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w k r n dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out ((resultAt w dst).eval v)=decide (N^k.eval v%r.eval v=1):=by
  have dv:(divisorAt w dst).eval v=dst.eval v+w.eval v:=rfl
  let start:=rows 0 m ((NativeWordNaturalPower.program w k n dst (divisorAt w dst)).rows v)
  have power:=NativeWordNaturalPower.powered w k n dst (divisorAt w dst) v m N nf (by rw [dv]) raw
  have one:1<2^w.eval v:=by
    simpa only [pow_zero] using (Nat.pow_lt_pow_right (by decide:1<2) positive)
  have division:=NativePublicDivision.tested w r (Term.constant 1) dst (divisorAt w dst) v start (N^k.eval v)
    positive rp rf one powerFit (by rw [dv]) power.2
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(division.1 i (by omega)).trans (power.1 i hi),division.2⟩

end Paper7.NativeOrderTest
#print axioms Paper7.NativeOrderTest.tested
