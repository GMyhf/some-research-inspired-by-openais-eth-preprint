import Paper7.PermissionBareLayoutContinuation

/-! An arbitrary fixed postprocessor on the real first-fit bank is
executed from the original signed CNF alone. All seven dimensions are
computed internally. Its selected prefix includes zero output bits. -/
namespace Paper7.PermissionBareLayoutFile
open DefinitionalCNF PermissionIndexedFile NativeBinary PermissionBareLayoutContinuation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def take_ (keep:Term 1):Term 4:=Family.Window.term (fun _=>PermissionExposedSourceFlags.L) keep
def bank {n:ℕ} (F:CNF (Fin n)):=rows 0 (memory (write F))
  (PermissionExposedAutomaticLayout.program.rows (PermissionExposedAutomaticLayout.dim F))

theorem original (P:Family 7) (keep:Term 1):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun l=>A*(l+1)^e) ∧
      ∀(n:ℕ) (F:CNF (Fin n)),n≤(write F).length →
        let k:=keep.eval (fun _=>(write F).length)
        Fields.bits (f (Fields.word (write F)))=NativeFamilyWindowFile.cells (rows 0 (bank F) (P.rows (env F))) k:=by
  obtain ⟨D,o,f,A,e,disk,calc_⟩:=PermissionBareHeader.binary_file (program P (take_ keep)) PermissionBareHeader.lengthTerm keep
  refine ⟨D,o,f,A,e,disk,?_⟩;intro n F small
  let v:=PermissionExposedAutomaticLayout.dim F;let v₁:Fin 1→ℕ:=fun _=>(write F).length
  have takev:(take_ keep).eval v=keep.eval v₁:=by
    change (Family.Window.term (fun _=>PermissionExposedSourceFlags.L) keep).eval v=_
    rw [Family.Window.term_value];rfl
  have before_:=
    evaluated F P (take_ keep) (memory (write F))
  have output:=calc_ n F small (PermissionBareHeader.limits F).2
  dsimp only
  rw [output]
  apply List.map_congr_left;intro j hj
  apply before_
  rw [takev];exact List.mem_range.mp hj

end Paper7.PermissionBareLayoutFile
#print axioms Paper7.PermissionBareLayoutFile.original
