import Paper7.NativeBinarySubtract
import Paper7.NativeBinaryMapTemplate

namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def subTemplate (w a b d s : Term k) : Family k:=
  .seq (complementTemplate w b d) (addTemplate w a d (d.plus w) s true)

theorem sub_template (w a b d s : Term k) (v : Fin k→ℕ) :
    (subTemplate w a b d s).rows v=subRows (w.eval v) (a.eval v) (b.eval v) (d.eval v) (s.eval v) := by
  simp only [subTemplate,Family.rows,complement_template,add_template,Term.plus,Term.eval,Bin.eval]
  rfl

#print axioms sub_template
end Paper7.NativeBinary
