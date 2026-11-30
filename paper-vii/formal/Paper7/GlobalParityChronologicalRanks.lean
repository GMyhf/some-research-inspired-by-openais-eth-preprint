import Paper7.GlobalParityOrderedOccurrence
import Paper7.PermissionBareVacancyRank

/-! The published fibre number is the count of earlier chronological
occurrences of the same variable. Its inverse reads the corresponding
prefix counts. These numbers use only actual rows and incidence labels. -/
noncomputable section
namespace Paper7.GlobalParityChronologicalRanks
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionBareVacancyRank
open scoped Classical
variable {V:Type} [DecidableEq V] (F:CNF V)
def flag (v:V) (i:ℕ):Bool:=if h:i<total F then decide (owner F ((numbering F).symm ⟨i,h⟩)=v) else false
theorem at_flag (v:V) (i:Fin (total F)):flag F v i.val=true ↔ owner F ((numbering F).symm i)=v:=by
  simp only [flag,dif_pos i.isLt,decide_eq_true_eq]
def marked (v:V):Fiber F v≃mark (flag F v) (total F) where
  toFun p:=⟨numbering F p.val,(at_flag F v _).mpr (by rw [Equiv.symm_apply_apply];exact p.property)⟩
  invFun i:=⟨(numbering F).symm i.val,(at_flag F v _).mp i.property⟩
  left_inv p:=Subtype.ext ((numbering F).symm_apply_apply p.val)
  right_inv i:=Subtype.ext ((numbering F).apply_symm_apply i.val)
def numbered (v:V):Fiber F v≃Fin (PermissionExposedCompactRank.rank (flag F v) (total F)):=
  (marked F v).trans (number _ _)
theorem count_ (v:V):count F v=PermissionExposedCompactRank.rank (flag F v) (total F):=
  (Fintype.card_congr (numbered F v)).trans (Fintype.card_fin _)
def order (v:V):Fiber F v≃Fin (count F v):=(numbered F v).trans (finCongr (count_ F v).symm)
theorem address (v:V) (p:Fiber F v):(order F v p).val=PermissionExposedCompactRank.rank (flag F v) (numbering F p.val).val:=rfl
theorem select (v:V) (i:Fin (count F v)):(numbering F ((order F v).symm i).val).val=select_ (flag F v) (total F) i.val:=by
  change (numbering F ((numbering F).symm _)).val=_
  rw [Equiv.apply_symm_apply];rfl
#print axioms address
#print axioms select
end Paper7.GlobalParityChronologicalRanks
end
