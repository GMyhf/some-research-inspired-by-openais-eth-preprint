import Paper7.NativePrimeTrialFormula
import Paper7.CircuitLanguageResidueSlices
import Paper7.NativePublicBinaryFiles
import Paper7.NativeValueChoiceBudgets
import Paper7.NormalBarrierSweep

/-! Every candidate primality decision and every surviving unary prime
record is produced on an ordinary tape. Trial divisors, zero and one,
and the prime two are all included in the actual finite search. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.PrimeFile
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Public BooleanTree
open PermissionExposedPackingFormula
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeValueOracle
attribute [local instance] Classical.propDecidable

def q : Term 1:=.var 0
def code : Family 1:=ResidueSlices.paint (.constant 1) (.constant 0)
  (PermissionBarePublicFormula.formula (NativePrimeTrialFormula.primeTest q.up))

theorem value (n : ℕ) :
    view (rows 0 (memory []) (code.rows ![n])) 0 1=[decide n.Prime] := by
  have means (j : ℕ) : Means
      (PermissionBarePublicFormula.formula (NativePrimeTrialFormula.primeTest q.up))
      (extend ![n] j) (memory []) 0 n.Prime := by
    apply equal (PermissionBarePublicFormula.meaning _ _ _ _)
    simpa only [q,Term.lifted,Term.eval,Matrix.cons_val_zero] using
      NativePrimeTrialFormula.prime_ q.up (extend ![n] j)
  obtain ⟨bits,_⟩:=ResidueSlices.painted (.constant 1) (.constant 0)
    (PermissionBarePublicFormula.formula (NativePrimeTrialFormula.primeTest q.up))
    (![n]) (memory []) (by intro j _;exact (means j).1)
  have bit:=bits ⟨0,by change 0<1;decide⟩
  change view (rows 0 (memory []) (code.rows ![n])) 0 1=_
  rw [view,view]
  congr 1
  apply bit.trans
  exact Bool.eq_iff_iff.mpr ((means 0).2.trans (by simp))

theorem raw : Prints (fun n : ℕ=>rawSource (by decide:1≤252) (![n]) [])
    (fun n=>[decide n.Prime]) := by
  obtain ⟨D,o,F,A,e,run_,show_⟩:=PermissionExposedSliceFile.ordinary code (by decide:1≤252) (.constant 0) (.constant 1)
  apply (copy _).raw run_;intro n
  exact (show_ (![n]) []).trans (value n)

theorem primality {α : Type} {src : α→Word} {n : α→ℕ}
    (number : Prints src (fun a=>tally (n a))) : Prints src (fun a=>[decide (n a).Prime]) := by
  have fields (j : Fin 1) : Prints src (fun a=>tally ((![n a]:Fin 1→ℕ) j)) := by
    fin_cases j;exact number
  exact (frame src (by decide:1≤252) (fun a=>![n a]) (fun _=>[]) fields (constant src [])).then_
    (raw.reindex n)

end Paper7.NormalBarrier.Isolation.PrimeFile
#print axioms Paper7.NormalBarrier.Isolation.PrimeFile.primality
