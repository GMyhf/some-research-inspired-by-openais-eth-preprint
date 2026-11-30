import Paper7.AlgebraPermissionGaussianDeterminant
import Paper7.RawFamilyRAMViews

/-! Return the entire signed determinant slice from a standard file
on one ordinary transducer with a common polynomial time bound. -/
namespace Paper7.PermissionGaussianMachine
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianMinors PermissionGaussianCapacity CircuitLanguages ReductionLanguages

theorem binary_file:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun n=>C*(n+1)^e) ∧
    ∀(N b:ℕ) (Z:ZSquare N),Height Z b→let w:=precision N b+1;let xs:=PermissionGaussianBoot.file w Z
      let source:=RawFamily.binarySource (by decide:2≤252) ![N,b] xs
      view (NativeBinary.memory (Fields.bits (f source))) (RawFamily.outputBase source+output N b) w=encode w (Z.det:Word w):=by
  obtain ⟨D,out,f,C,e,printer,values⟩:=RawFamily.array_files family (by decide)
  refine ⟨D,out,f,C,e,printer,?_⟩;intro N b Z bound
  let v:Fin 2→ℕ:=![N,b];let w:=precision N b+1;let xs:=PermissionGaussianBoot.file w Z
  have h:=values v xs (output N b) w
  rw [printed] at h
  exact h.trans (result N b Z bound)

#print axioms binary_file
end Paper7.PermissionGaussianMachine
