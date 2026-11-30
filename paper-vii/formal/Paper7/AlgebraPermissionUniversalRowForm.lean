import Paper7.AlgebraPermissionUniversalIndexedCNF
import Paper7.AlgebraPermissionUniversalSoft

/-! Actual raw variable/equality and signed OR row formulas. These
identities permit ports, clause indices and declared variables to be
transported separately without changing their physical tables. -/
namespace Paper7.PermissionUniversalRowForm
open Finset DefinitionalCNF CNFCloning SourceFormula CNFPortNetwork PermissionUniversalSoft
  PermissionUniversalClause PermissionUniversalIndexedCNF
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {X V E C:Type}

noncomputable def copy (o:E→V) (r:E→Bool) (v:V):ℤ:=∑b:Bool,if ∀e,o e=v → r e=b then 1 else 0
noncomputable def disj (D:Clause V) (r:Fin D.length→Bool):ℤ:=if ok D r then 1 else 0

theorem formula_eq [Fintype V] (F:CNF V) (z:Position F×Bool→Bool):formula F z=
    (∏v:V,copy (owner F) (fun e=>z (e,false)) v)*∏c:Fin F.length,disj F[c] (fun j=>z (⟨c,j⟩,true)):=by
  unfold formula;rw [Fintype.prod_sum_type];apply congrArg₂ (·*·)
  · apply prod_congr rfl;intro v _;unfold physicalTable WireCopies.table copy
    apply sum_congr rfl;intro s _
    split_ifs with h h' h'
    · rfl
    · exact (h' (fun e he=>h ⟨e,he⟩)).elim
    · exact (h (fun e=>h' e.val e.property)).elim
    · rfl
  · rfl

theorem change_ports (P:X≃E) (o:E→V) (r:E→Bool) (v:V):
    copy o r v=copy (o∘P) (r∘P) v:=by
  unfold copy;apply sum_congr rfl;intro b _;apply if_congr _ rfl rfl
  exact ⟨fun h e=>h (P e),fun h e=>by obtain ⟨q,rfl⟩:=P.surjective e;exact h q⟩

theorem ok_iff (D:Clause V) (r:Fin D.length→Bool):ok D r=true ↔
    ∃j:Fin D.length,(if D[j].2 then r j else !(r j))=true:=by
  simp [ok]

theorem indexed [Fintype C] (cl:C→Clause V) (z:Position (file cl)→Bool) (c:C):
    disj (file cl)[row cl c] (fun j=>z ⟨row cl c,j⟩)=disj (cl c) (fun j=>z (ports cl ⟨c,j⟩)):=by
  unfold disj;apply if_congr _ rfl rfl;rw [ok_iff,ok_iff]
  let eq:=finCongr (congrArg List.length (at_row cl c).symm)
  have val (j:Fin (cl c).length):(file cl)[row cl c][eq j]=(cl c)[j]:=at_port cl ⟨c,j⟩
  constructor
  · rintro ⟨j,h⟩;obtain ⟨i,rfl⟩:=eq.surjective j
    rw [val] at h;exact ⟨i,h⟩
  · rintro ⟨i,h⟩;refine ⟨eq i,?_⟩;rw [val];exact h

#print axioms formula_eq
#print axioms indexed
end Paper7.PermissionUniversalRowForm
