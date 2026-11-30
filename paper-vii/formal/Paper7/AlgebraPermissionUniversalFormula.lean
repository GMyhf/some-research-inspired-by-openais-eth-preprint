import Paper7.AlgebraPermissionUniversalHeight

/-! On an explicit CNF in which each variable occurs, every actual
hard row is Boolean. The right endpoint decodes the model count,
including the original signed literal rows. -/
namespace Paper7.PermissionUniversalFormula
open Finset DefinitionalCNF CNFCloning SourceFormula CNFPortNetwork PermissionUniversalRight
  PermissionUniversalSoft PermissionUniversalDecode PermissionUniversalHeight FinitePrecision
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem boolean_rows (F:CNF V) (used:Function.Surjective (owner F)) (z:Position F×Bool→Bool):
    |formula F z|≤1:=by
  unfold formula;rw [Finset.abs_prod]
  calc
    _≤∏_v:Nodes F,(1:ℤ):=by
      apply prod_le_prod (fun _ _=>abs_nonneg _);intro v _
      cases v with
      | inl v=>
        obtain ⟨p,hp⟩:=used v
        simp only [physicalTable,WireCopies.table]
        rw [Fintype.sum_bool]
        split_ifs with h j j
        · have bad:=(h ⟨p,hp⟩).symm.trans (j ⟨p,hp⟩);contradiction
        all_goals norm_num
      | inr j=>simp only [physicalTable,clauseTable];split_ifs <;> norm_num
    _=1:=by simp

omit [DecidableEq V] in
theorem models (F:CNF V):hard (formula F)=(Fintype.card {z:V→Bool // Holds F z}:ℤ):=by
  rw [←identity];exact count F

theorem limit (F:CNF V):Fintype.card {z:V→Bool // Holds F z}≤2^(Fintype.card V):=by
  simpa using (Fintype.card_le_of_injective (Subtype.val (p:=Holds F)) Subtype.val_injective)

theorem original (F:CNF V) (used:Function.Surjective (owner F)) (a k M p:ℕ) (columns:2*k≤M)
    (packets:2*Fintype.card (Position F)*2^a≤M) (active:0<a) (size:0<M) (precision:8*M<p)
    (fit:Fintype.card V+1≤2^a):
    PermissionUniversalDecode.read a k p (((2:ℤ)^k*soft (formula F) (edge (coeff a)):ℤ):Word p)=
      (Fintype.card {z:V→Bool // Holds F z}:ℤ):=
  instance_word a k M p _ (boolean_rows F used) columns packets active size precision _ _ (models F) (limit F) fit

#print axioms boolean_rows
#print axioms original
end Paper7.PermissionUniversalFormula
