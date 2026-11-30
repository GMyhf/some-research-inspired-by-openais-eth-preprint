import Paper7.GlobalParityChronologicalNames

/-! Numerical successor addressing for both actual implication cycles.
The selected occurrence is obtained by the finite chronological scan,
even when a first-clone root has no occurrences. -/
noncomputable section
namespace Paper7.GlobalParityIndexClones
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityChronologicalRanks GlobalParityChronologicalNames
open PermissionBareVacancyRank
open scoped Classical
variable {V:Type} [DecidableEq V] (F:CNF V)
def firstName (ids:V≃Fin n) (v:V) (j:ℕ):ℕ:=if j=0 then (ids v).val else n+select_ (flag F v) (total F) (j-1)
theorem first_name (ids:V≃Fin n) (v:V) (j:Fin (count F v+1)):
    (first_ F ids ⟨v,j⟩).val=firstName F ids v j.val:=by
  refine Fin.cases ?_ (fun i=>?_) j
  · exact (root_id F ids v).trans (by simp [firstName])
  · change n+(numbering F ((order F v).symm i).val).val=_
    rw [select];simp [firstName]
theorem first_next (ids:V≃Fin n) (v:V) (j:Fin (count F v+1)):
    (first_ F ids (next F ⟨v,j⟩)).val=firstName F ids v ((j.val+1)%(count F v+1)):=by
  change (first_ F ids ⟨v,finRotate _ j⟩).val=_
  rw [first_name]
  obtain last|earlier:=eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt)
  · have eq:j=Fin.last (count F v):=Fin.ext last
    rw [eq,finRotate_last,Fin.val_zero,Fin.val_last,Nat.mod_self]
  · rw [show finRotate _ j=⟨j.val+1,by omega⟩ from finRotate_of_lt earlier,Nat.mod_eq_of_lt (by omega)]
theorem second_name (v:V) (j:Fin (count F v)):(secondIds F ⟨v,j⟩).val=select_ (flag F v) (total F) j.val:=by
  exact select F v j
theorem second_next (v:V) (j:Fin (count F v)):
    (secondIds F (OccurrenceCycle.rotate F ⟨v,j⟩)).val=select_ (flag F v) (total F) ((j.val+1)%(count F v)):=by
  change (secondIds F ⟨v,finRotate _ j⟩).val=_;rw [second_name]
  generalize h:count F v=m at j ⊢
  cases m with
  | zero=>exact Fin.elim0 j
  | succ k=>
    obtain last|earlier:=eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt)
    · have eq:j=Fin.last k:=Fin.ext last
      rw [eq,finRotate_last,Fin.val_zero,Fin.val_last,Nat.mod_self]
    · rw [show finRotate _ j=⟨j.val+1,by omega⟩ from finRotate_of_lt earlier,Nat.mod_eq_of_lt (by omega)]
#print axioms first_next
#print axioms second_next
end Paper7.GlobalParityIndexClones
end
