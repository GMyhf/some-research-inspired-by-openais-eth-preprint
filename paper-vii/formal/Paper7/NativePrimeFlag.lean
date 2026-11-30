import Paper7.NativePrimeTrialFormula
import Paper7.CircuitLanguageResidueSlices

namespace Paper7.NativePrimeFlag
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula CircuitLanguages.Preparation

def code (q flag:Term k):Family k:=ResidueSlices.paint (.constant 1) flag
  (PermissionBarePublicFormula.formula (NativePrimeTrialFormula.oddTest q.up))

theorem written (q flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((code q flag).rows v)
    out (flag.eval v)=decide ((q.eval v).Prime ∧ q.eval v≠2) ∧
      ∀j:ℕ,j<flag.eval v→ out j=m j:=by
  have meaning_ (j:ℕ):Means (PermissionBarePublicFormula.formula (NativePrimeTrialFormula.oddTest q.up))
      (extend v j) m (flag.eval v) ((q.eval v).Prime ∧ q.eval v≠2):=by
    apply equal (PermissionBarePublicFormula.meaning _ _ _ _)
    simpa only [Term.lifted] using NativePrimeTrialFormula.odd_ q.up (extend v j)
  obtain ⟨bits,old⟩:=ResidueSlices.painted (.constant 1) flag
    (PermissionBarePublicFormula.formula (NativePrimeTrialFormula.oddTest q.up)) v m
    (fun j _=>(meaning_ j).1)
  refine ⟨?_,old⟩
  have bit:=bits ⟨0,by change 0<1;decide⟩
  simp only [Nat.add_zero] at bit
  exact bit.trans (Bool.eq_iff_iff.mpr ((meaning_ 0).2.trans (by simp)))

end Paper7.NativePrimeFlag
#print axioms Paper7.NativePrimeFlag.written
