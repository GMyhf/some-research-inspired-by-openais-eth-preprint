import Paper7.PermissionBareVacantRows
import Paper7.PermissionBareLayoutWindow

/-! The exposing regular-segment flags and hiding ordinary-seat flags
are both obtained from the single immutable final first-fit bank. -/
namespace Paper7.PermissionBareVacantProgram
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open PermissionExposedSourceFlags PermissionExposedAutomaticLayout PermissionExposedMeasuredLayout
open PermissionExposedRawLayoutFile PermissionExposedFirstFit
open PermissionBareLayoutContinuation PermissionBareVacantRows PermissionBareLayoutFile
open DNNF.Explicit.NativeLayout DefinitionalCNF PermissionDiagonalOrder PermissionIndexedFile
open CircuitLanguages.Preparation

def count:Term 7:=h.up.up
def bins:Term 7:=(ResidueSlices.index 5).up
def slots:Term 7:=ResidueSlices.index 6
def start:Term 7:=(baseT limit.up (highT X.up M.up h)).up.up
def after_:Term 7:=start.plus (((((Term.constant 2).times count).times bins)).plus
  (count.times ((bins.plus (.constant 2)).times (bins.times slots))))
def n₀:Term 7:=amount bins slots
def doubled:Term 7:=slots.plus slots
def n₁:Term 7:=amount bins doubled
def end_ (loc n:Term 7):Term 7:=let g:=PermissionBarePrefixMachine.gridA loc n
  g.plus ((n.plus (.constant 1)).times (n.plus (.constant 1)))
def second:Term 7:=end_ after_ n₀
def top:Term 7:=end_ second n₁
def code:Family 7:=.seq (program start count bins slots slots after_) (program start count bins slots doubled second)

theorem fields {n:ℕ} (F:CNF (Fin n)):
    let v:=env F
    count.eval v=total F ∧ bins.eval v=bins_ F ∧ slots.eval v=slots_ F ∧ start.eval v=address F ∧
      after_.eval v=address F+PermissionExposedMeasuredLayout.cells (total F) (bins_ F) (slots_ F):=by
  have h₀:count.eval (env F)=total F:=by simp only [count,env,Term.lifted,h,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have h₁:bins.eval (env F)=bins_ F:=by simp only [bins,env,Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have h₂:slots.eval (env F)=slots_ F:=rfl
  have h₃:start.eval (env F)=address F:=by simp only [start,env,Term.lifted,address]
  refine ⟨h₀,h₁,h₂,h₃,?_⟩
  simp only [after_,Term.plus,Term.eval,Bin.eval,Term.times_value,h₀,h₁,h₂,h₃,PermissionExposedMeasuredLayout.cells]

theorem span_ (b n:Term 7) (v:Fin 7→ℕ):
    (end_ b n).eval v=(PermissionBarePrefixMachine.gridA b n).eval v+(n.eval v+1)*(n.eval v+1):=by
  simp only [end_,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem grid_after (b n:Term 7) (v:Fin 7→ℕ):b.eval v+n.eval v<(PermissionBarePrefixMachine.gridA b n).eval v:=by
  change _<((b.eval v+n.eval v)+1)+(n.eval v+1);omega

theorem inside (b n:Term 7) (v:Fin 7→ℕ) (i j:ℕ) (hi:i≤n.eval v) (hj:j≤n.eval v):
    PermissionExposedShiftMachine.spot ((PermissionBarePrefixMachine.gridA b n).eval v) (n.eval v+1) i j<(end_ b n).eval v:=by
  rw [span_]
  have hit:=Cuboid.inside ((PermissionBarePrefixMachine.gridA b n).eval v) (n.eval v+1) 1 (n.eval v+1) i 0 j
    (by omega) (by decide) (by omega)
  simpa [PermissionExposedShiftMachine.spot,Cuboid.index] using hit

end Paper7.PermissionBareVacantProgram
#print axioms Paper7.PermissionBareVacantProgram.inside
