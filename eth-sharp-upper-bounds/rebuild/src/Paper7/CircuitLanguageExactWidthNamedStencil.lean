import Paper7.CircuitLanguageExactWidthNamedCell

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open Relativized NativeBoolean WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactOutput CompactMemory QuerySegments Cuboid
open ReductionLanguages CircuitEncoding.Code

def rowCap (N : Term k):=(N.plus (.constant 2)).times (.constant 60)
def colCap (N : Term k):=(N.plus (.constant 2)).times (.constant 700)
def atCell (N : Term k):=cell N.up.up (last k).up (last (k+1))
def stencil (N : Term k):Formula (k+3):=.branch (column k) (.constant 0)
  (FormulaFootprint.lifted (atCell N).mask) (FormulaFootprint.lifted (atCell N).data)
def family (N : Term k):Family k:=.seq (CompactMemory.program (capacity N)) (PairGrid.paint (rowCap N) (colCap N) (stencil N))
def output (N : Term k):=PairGrid.selection (rowCap N) (colCap N) (stencil N)

theorem one_cell (D : Description) (N : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (sz:N.eval v=fileLength D)
    (H:Ready (raw D) m ((capacity N).eval v) 0) (r j : ℕ):
    (if (stencil N).value (env v r j 0) m then some ((stencil N).value (env v r j 1) m) else none)=
      ((parts D (width D.inputs (fileLength D+base D.inputs)))[r]?).bind (fun row=>row[j]?):=by
  let V:=extend (extend v r) j
  have tag (h : ℕ):(column k).eval (env v r j h)=h:=(selections v r j h).2.2
  rw [stencil,UniformTableau.branch_value,UniformTableau.branch_value,tag,tag]
  simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
  change (if (FormulaFootprint.lifted (atCell N).mask).value (extend V 0) m then some ((FormulaFootprint.lifted (atCell N).data).value (extend V 1) m) else none)=_
  rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
  simpa only [V,Term.lifted,last_at] using cell_value D N.up.up (last k).up (last (k+1)) V m
    (by simpa only [V,Term.lifted] using sz) (by simpa only [V,capacity_value,Term.lifted] using H)


end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.one_cell

