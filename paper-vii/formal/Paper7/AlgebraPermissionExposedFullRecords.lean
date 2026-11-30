import Paper7.AlgebraPermissionExposedTrimmedRecords
import Paper7.AlgebraPermissionExposedOriginalRows

/-! The complete physically addressed stream of records agrees with
the standard signed-CNF clauses of the exact chronological query.
The compact original variable numbering and all private indices are
fixed by the input records and their chronological order. -/
namespace Paper7.PermissionExposedFullRecords
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed PermissionExposedCompactRank
  PermissionExposedOrderedBytes PermissionExposedTrimmedRecords PermissionExposedPathLetters PermissionExposedWriteLoop
  PermissionExposedOriginalRows PermissionExposedLinkBlocks PermissionExposedSubdivisionBytes
open scoped Classical
variable {n:ℕ} (F:CNF (Fin n))

theorem old_part (k w:ℕ):
    (List.ofFn (oldBytes (k:=k) (trimmed F) (ids F) w)).flatten=tape (row_ F k w) F.length:=by
  rw [tape,tape_eq]
  apply congrArg List.flatten;apply List.ext_getElem
  · simp only [List.length_ofFn,PermissionExposedUsed.length_]
  · intro j h₁ h₂
    simp only [List.length_ofFn] at h₁ h₂
    let c:Fin F.length:=⟨j,h₂⟩
    simp only [List.getElem_ofFn,row_,dif_pos h₂]
    exact old F c k w

theorem new_part (x y z w:ℕ):
    ((List.ofFn fun i:Fin (total (trimmed F))=>List.ofFn fun j:Fin (length x y z)=>
      newBytes (trimmed F) (ids F) (ray x y z) w ((numbering (trimmed F)).symm i) j).flatten).flatten=
    bytes_ (compact F) (Fintype.card (Used F)) (total F) x y z w:=by
  rw [List.flatten_flatten,List.map_ofFn,bytes_,tape,tape_eq]
  apply congrArg List.flatten;apply List.ext_getElem
  · simp only [List.length_ofFn,ports]
  · intro i h₁ h₂
    simp only [List.length_ofFn] at h₁ h₂
    simp only [List.getElem_ofFn,Function.comp_apply,tape,tape_eq]
    apply congrArg List.flatten;apply congrArg List.ofFn;funext j
    let v:Fin (total F):=⟨i,h₂⟩
    let e:=(numbering F).symm v
    have eq_:((numbering (trimmed F)).symm ⟨i,h₁⟩)=places F e:=by
      apply (numbering (trimmed F)).injective;apply Fin.ext
      rw [Equiv.apply_symm_apply,PermissionExposedPathFields.original_rank,show numbering F e=v from (numbering F).apply_symm_apply v]
    rw [eq_]
    have step:=link F e x y z w j
    rwa [show numbering F e=v from (numbering F).apply_symm_apply v] at step

theorem formula_clauses (x y z w:ℕ):clauses w (formula F x y z)=
    tape (row_ F (length x y z) w) F.length++
      bytes_ (compact F) (Fintype.card (Used F)) (total F) x y z w:=by
  rw [PermissionExposedInputFile.rows_eq,List.flatMap_def,formula,all_rows,List.flatten_append,old_part,new_part]

#print axioms formula_clauses
end Paper7.PermissionExposedFullRecords
