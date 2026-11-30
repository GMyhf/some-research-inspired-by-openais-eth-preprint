import Paper7.AlgebraPermissionExposedPairFilter
import Paper7.AlgebraPermissionExposedNativeQueries

/-! In the explicit-declaration encoding all declared variables are
charged to the input, including when most of them do not occur in any
clause. This ordinary printer needs no compact-source promise. -/
namespace Paper7.PermissionExposedDeclaredBatch
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedDoubleWire PermissionExposedDoubleSource
  PermissionExposedNativeQueries PermissionExposedPairStream PermissionExposedSourceFlags WordSimulation.MultiTape
  CounterCode.Stmt.Emitter Interpreter CircuitLanguages ReductionLanguages
open scoped Classical

def bound:Term 4:=L.plus X
def Y:=PermissionExposedNativeHost.program
def start:=PermissionExposedNativeHost.start
def length_:=PermissionExposedNativeHost.length_
theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,Preparation.PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3),
      Fields.bits (f (PermissionExposedAutomaticLayout.source F))=(list_ F small three).flatMap wire:=by
  obtain ⟨D,o,f,C,e,run,extract⟩:=PermissionExposedPairFilter.selected_file (program Y start length_ bound) (by decide)
    (PermissionExposedBatchSource.startT bound) (countT length_ bound)
  refine ⟨D,o,f,C,e,run,?_⟩;intro n F small three
  let v:=PermissionExposedAutomaticLayout.dim F;let A:=bound.eval v;let ps:=slots F A Y start length_
  obtain ⟨w,m⟩:=PermissionBareHeader.limits F
  have bnd:A=(write F).length+n:=rfl
  have dims:∀i,v i≤A:=by
    intro i;rw [bnd];fin_cases i
    · exact w.le.trans (Nat.le_add_right ..)
    · exact m.trans (Nat.le_add_right ..)
    · exact Nat.le_add_right .. 
    · exact Nat.le_add_left ..
  obtain ⟨size,seen,data⟩:=computed F three Y start length_ bound v ⟨rfl,rfl,rfl,rfl⟩ dims
  have value:=extract v (write F) ps (size.trans (count_eval length_ bound v).symm)
    (by rw [PermissionExposedBatchSource.start_eval];exact seen)
  exact value.trans (data.trans (congrArg (List.flatMap wire) (whole F small three)))

#print axioms ordinary
end Paper7.PermissionExposedDeclaredBatch
