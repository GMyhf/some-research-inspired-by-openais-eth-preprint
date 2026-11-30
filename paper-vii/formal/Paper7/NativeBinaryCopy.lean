import Paper7.NativeBinaryMapDisjoint
import Paper7.NativeBinaryMask
import Paper7.NativeBinaryMapTemplate

/-! Copy an entire computed word back to its designated register.
The untouched bank, source data and public file bytes are all preserved. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def copyRows (w a d : ℕ) := mapRows w (fun i=>a+i) (fun i=>a+i) d (fun x _=>x)

theorem copy_value (w a d : ℕ) (m : ℤ→Bool) (disj : a+w≤d ∨ d+w≤a) :
    view (rows 0 m (copyRows w a d)) d w=view m a w := by
  have source : ∀i,i<w → a+i<d ∨ d+w≤a+i:=by intro i hi;omega
  rw [copyRows,map_disjoint w _ _ d _ m source source,view_ofFn]

theorem copy_other (w a d j : ℕ) (m : ℤ→Bool) (other : j<d ∨ d+w≤j) :
    rows 0 m (copyRows w a d) j=m j:=map_outside w _ _ d _ m j other

def copyTemplate (w a d : Term k) : Family k:=
  mapTemplate w (a.up.plus (.var (Fin.last k))) (a.up.plus (.var (Fin.last k))) d (fun x _=>x)

theorem copy_template (w a d : Term k) (v : Fin k→ℕ) :
    (copyTemplate w a d).rows v=copyRows (w.eval v) (a.eval v) (d.eval v) := by
  simp only [copyTemplate,map_template,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last]
  rfl

#print axioms copy_value
end Paper7.NativeBinary
