import Paper7.NativeDfsPointRegisters
import Paper7.NativeDfsPhysicalFields

/-! One fixed ordinary machine produces the complete parameter file
for the selected interpolation point from the original integer data. -/
noncomputable section
namespace Paper7.NativeDfsSchedule.Point
open NativePhysicalSlots.Stream NativeDfsNetwork.Scan NativeGraphFrame NativeBinary NativeMesh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def allFields:Fin 9→Cell 8:=Fin.lastCases probes registers
def sheet (m p:ℕ) (t:Points a u):Fin 9→ℕ:=Fin.lastCases (1+m*(2*2^a-1)) (answers m p t)
def bound:Term 8:=addLimits allFields

theorem file:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀(v:Fin 8→ℕ) (raw:List Bool),0<v 4→v 4≤v 3→NativePrinted.leafThreshold (v 3) (v 3/v 4).log2<v 0→0<(v 3/v 4).log2→
    ∀t:Points (NativePrinted.exponent (v 3/v 4).log2 (v 5)) (NativePrinted.levels (v 3/v 4).log2 (v 5)),v 6=t.val.val→
    f (RawFamily.binarySource (by decide:8≤252) v raw)=RawFamily.binarySource (by decide:9≤252) (sheet (v 0) (v 7) t) []:=by
  let plan:=fieldFrame (by decide:9≤252) allFields skip_
  obtain ⟨Z,o,f,A,b,T,writes⟩:=physical (by decide:8≤252) computed plan bound lastRow
  refine ⟨Z,o,f,A,b,T,?_⟩;intro v raw pos live active large t at_
  let m:=Interpreter.rows 0 (memory raw) (computed.rows v);let cap:=lastRow.eval v;let nums:=sheet (v 0) (v 7) t
  obtain ⟨ff,probe⟩:=values v (memory raw) pos live active large t at_
  have valid (i:Fin 9):Exact (allFields i) v m cap (nums i):=by
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [allFields,nums,sheet,Fin.lastCases_last] using probe
    · simpa only [allFields,nums,sheet,Fin.lastCases_castSucc] using ff j
  have limit (i:Fin 9):nums i<bound.eval v:=(valid i).1.trans_le (within allFields v i)
  have printed:=writes v raw ((Nat.zero_le _).trans_lt (limit 0))
  have out:=field_frame (by decide:9≤252) allFields skip_ (bound.eval v) v m cap nums valid limit
  rw [skipped] at out
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word (printed.trans out)).trans (Fields.word_bits _))
end Paper7.NativeDfsSchedule.Point
#print axioms Paper7.NativeDfsSchedule.Point.file
