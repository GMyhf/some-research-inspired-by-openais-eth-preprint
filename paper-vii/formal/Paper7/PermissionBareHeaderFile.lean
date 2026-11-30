import Paper7.PermissionBareHeaderProgram
import Paper7.NativeFamilyWindowFile

/-! One fixed ordinary machine runs the supplied fixed four-parameter
program from the bare original indexed CNF. It physically writes the
whole selected RAM window, including zero bits, and genuinely halts. -/
namespace Paper7.PermissionBareHeader
open DefinitionalCNF PermissionIndexedFile NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Interpreter

theorem binary_file (F:Family 4) (limit keep:Term 1):
    ∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D out f (fun l=>C*(l+1)^e) ∧
      ∀(n:ℕ) (A:CNF (Fin n)),let v:Fin 1→ℕ:=fun _=>(write A).length
        n≤limit.eval v → A.length≤limit.eval v →
        Fields.bits (f (Fields.word (write A)))=
          NativeFamilyWindowFile.cells (rows 0 (memory (write A)) (F.rows (dims A))) (keep.eval v):=by
  let G:=program F limit keep
  obtain ⟨C,e,print_⟩:=NativeFamilyWindowFile.ordinary G keep
  refine ⟨_,_,NativeFamilyWindowFile.returned G keep,C,e,print_,?_⟩
  intro n A;dsimp only
  intro vars cls
  rw [NativeFamilyWindowFile.bytes]
  apply List.map_congr_left;intro j hj
  exact from_bytes A F limit keep _ rfl vars cls j (List.mem_range.mp hj)

end Paper7.PermissionBareHeader
#print axioms Paper7.PermissionBareHeader.binary_file
