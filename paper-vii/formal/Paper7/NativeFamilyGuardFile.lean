import Paper7.NativeFamilyGuardTemplate
import Paper7.RawFamilyRAMViews

/-! The data-dependent branch has a complete ordinary binary-file
interface, including its true halting time and every retained RAM bit. -/
namespace Paper7.NativeFamilyGuard
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter CircuitLanguages

theorem binary_file (F:Family k) (flag:Term k) (hk:k≤252):
    ∃D:ReductionLanguages.Decider,∃out:Fin D.k,∃compute:ReductionLanguages.Input→ReductionLanguages.Input,∃A c:ℕ,
      Preparation.PrintsWithin D out compute (fun N=>A*(N+1)^c) ∧
      ∀(v:Fin k→ℕ) (xs:List Bool) (a w:ℕ),a+w≤(ceiling F flag).eval v →
        let source:=RawFamily.binarySource hk v xs
        view (NativeBinary.memory (Fields.bits (compute source))) (RawFamily.outputBase source+a) w=
          if NativeBinary.memory xs (flag.eval v) then
            view (rows 0 (NativeBinary.memory xs) (F.rows v)) a w
          else view (NativeBinary.memory xs) a w:=by
  obtain ⟨D,out,compute,A,c,printer,values⟩:=RawFamily.array_files (template F flag) hk
  refine ⟨D,out,compute,A,c,printer,?_⟩
  intro v xs a w bound
  dsimp only
  rw [values v xs a w]
  simp only [view_ofFn]
  cases bit:NativeBinary.memory xs (flag.eval v) <;>
    apply congrArg List.ofFn <;> funext i
  · have cell:=executed F flag v (NativeBinary.memory xs) (a+i.val) (by have:=i.isLt;omega)
    simpa only [bit,Bool.false_eq_true,if_false] using cell
  · have cell:=executed F flag v (NativeBinary.memory xs) (a+i.val) (by have:=i.isLt;omega)
    simpa only [bit,if_true] using cell

#print axioms binary_file
end Paper7.NativeFamilyGuard
