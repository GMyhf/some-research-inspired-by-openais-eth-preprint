import Paper7.OrdinaryMenuPaddedSize
import Paper7.OrdinaryMenuPermissionTables
import Paper7.FinitePrecisionSameSigns

/-! The actual old prefix and singleton suffix of a padded chronological
formula. Their literal positions are numbered by the original row and
within-row indices, then by the appended variable name. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.LiteralPorts
open DefinitionalCNF OrdinaryMenuThreshold CNFCloning OrdinaryPermissions SourceFormula
open NativeNetwork SourceHost
open scoped Classical
variable {X : Type} {k : ℕ} (S : CNF X) (sign : Fin k→Bool)
local notation "H" => host S sign

def appended (j : Fin k) : Fin (H).length := ⟨S.length+j.val,by rw [rows];omega⟩

theorem appended_row (j : Fin k) : H[appended S sign j]=[(Sum.inr j,sign j)] := by
  change (rename (Sum.inl (β:=Fin k)) S++rename (Sum.inr (α:=X)) (unitRows sign))[S.length+j.val]'(appended S sign j).isLt=_
  rw [List.getElem_append_right (by simp [rename])]
  simp [rename,unitRows]

def singleton (j : Fin k) : Position H :=
  ⟨appended S sign j,⟨0,by rw [appended_row];simp⟩⟩

def clauses : Fin S.length⊕Fin k ≃ Fin (H).length :=
  finSumFinEquiv.trans (finCongr (rows S sign).symm)
@[simp] theorem clause_old (i : Fin S.length) : clauses S sign (Sum.inl i)=clause S sign i := Fin.ext rfl
@[simp] theorem clause_new (j : Fin k) : clauses S sign (Sum.inr j)=appended S sign j := Fin.ext rfl

def positions [Fintype X] : Position S⊕Fin k ≃ Position H := by
  let f : Position S⊕Fin k → Position H := Sum.elim (occurrence S sign) (singleton S sign)
  apply Equiv.ofBijective f
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro v w eq_
    have index := congrArg (fun p : Position H=>p.1.val) eq_
    cases v with
    | inl v =>
      cases w with
      | inl w => exact congrArg Sum.inl ((occurrence S sign).injective eq_)
      | inr w =>
        change v.1.val=S.length+w.val at index
        have bound := v.1.isLt
        omega
    | inr v =>
      cases w with
      | inl w =>
        change S.length+v.val=w.1.val at index
        have bound := w.1.isLt
        omega
      | inr w =>
        change S.length+v.val=S.length+w.val at index
        exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel index))
  · rw [Fintype.card_sum,Fintype.card_fin,PhysicalCells.positions,PhysicalCells.positions,literal_count]

@[simp] theorem old [Fintype X] (p : Position S) : positions S sign (Sum.inl p)=occurrence S sign p := rfl
@[simp] theorem fresh [Fintype X] (j : Fin k) : positions S sign (Sum.inr j)=singleton S sign j := rfl

theorem old_literal (p : Position S) :
    H[(occurrence S sign p).1][(occurrence S sign p).2]=(Sum.inl (owner S p),S[p.1][p.2].2) := by
  have eq_ := List.getElem_of_eq (original_clause S sign p.1) (i:=p.2.val) (by
    rw [original_clause,List.length_map]
    exact p.2.isLt)
  simpa only [List.getElem_map,owner] using eq_

theorem new_literal (j : Fin k) :
    H[(singleton S sign j).1][(singleton S sign j).2]=(Sum.inr j,sign j) := by
  exact List.getElem_of_eq (appended_row S sign j) (i:=0) (by rw [appended_row];simp)

@[simp] theorem owner_old (p : Position S) : owner H (occurrence S sign p)=Sum.inl (owner S p) :=
  congrArg Prod.fst (old_literal S sign p)
@[simp] theorem owner_new (j : Fin k) : owner H (singleton S sign j)=Sum.inr j :=
  congrArg Prod.fst (new_literal S sign j)

end Paper7.OrdinaryMenuCore.Padded.LiteralPorts
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.positions
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.old_literal
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.new_literal
