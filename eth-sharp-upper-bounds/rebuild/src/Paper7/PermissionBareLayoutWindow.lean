import Paper7.PermissionBareLayoutDimensions

/-! Every actual RAM cell below a postprocessor's own geometry term is
included in the ordinary returned file. Growth of all seven parameters
is charged to the same bare source length. -/
namespace Paper7.PermissionBareLayoutFile
open PermissionBareLayoutContinuation DefinitionalCNF PermissionIndexedFile NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem cells (P:Family 7) (T:Term 7):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun l=>A*(l+1)^e) ∧
      ∀(n:ℕ) (F:CNF (Fin n)),n≤(write F).length → ∀j<T.eval (env F),
        memory (Fields.bits (f (Fields.word (write F)))) j=rows 0 (bank F) (P.rows (env F)) j:=by
  obtain ⟨D,o,f,A,e,disk,run⟩:=original P (budget T)
  refine ⟨D,o,f,A,e,disk,?_⟩;intro n F small j hj
  have h:=run n F small;dsimp only at h;rw [h]
  let v₁:Fin 1→ℕ:=fun _=>(write F).length;let bound:=(budget T).eval v₁
  let m:=rows 0 (bank F) (P.rows (env F))
  have fit:j<bound:=hj.trans_le (enough F small T)
  have eq:=memory_at (NativeFamilyWindowFile.cells m bound) ⟨j,by simpa [NativeFamilyWindowFile.cells] using fit⟩
  simpa only [NativeFamilyWindowFile.cells,List.get_eq_getElem,List.getElem_map,List.getElem_range] using eq

end Paper7.PermissionBareLayoutFile
#print axioms Paper7.PermissionBareLayoutFile.cells
