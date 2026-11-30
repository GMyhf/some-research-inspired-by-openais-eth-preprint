import Paper7.AlgebraPermissionUniversalClause
import Mathlib.Logic.Equiv.Prod

/-! Explicit ordinary literal lists from indexed clauses, with a
bijection on each real occurrence port and its value and sign. -/
namespace Paper7.PermissionUniversalIndexedCNF
open DefinitionalCNF CNFCloning
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {C V:Type} [Fintype C] (cl:C→Clause V)
noncomputable def file:CNF V:=List.ofFn (fun i:Fin (Fintype.card C)=>cl ((Fintype.equivFin C).symm i))
noncomputable def row:C≃Fin (file cl).length:=(Fintype.equivFin C).trans (finCongr (by simp [file]))

theorem at_row (c:C):(file cl)[row cl c]=cl c:=by
  simp [file,row]

abbrev Occ:=(c:C)×Fin (cl c).length
noncomputable def ports:Occ cl≃Position (file cl):=
  (Equiv.sigmaCongrRight (fun c=>finCongr (congrArg List.length (at_row cl c).symm))).trans (Equiv.sigmaCongrLeft (β:=fun i:Fin (file cl).length=>Fin (file cl)[i].length) (row cl))

theorem at_port (q:Occ cl):(file cl)[(ports cl q).1][(ports cl q).2]=(cl q.1)[q.2]:=by
  rcases q with ⟨c,j⟩
  change (file cl)[row cl c][j.val]'_=(cl c)[j.val]
  simp only [at_row]

theorem holds (x:V→Bool):Holds (file cl) x ↔ ∀c:C,clauseValue x (cl c)=true:=by
  simp only [Holds,file,List.mem_ofFn]
  constructor
  · intro h c;apply h;exact ⟨Fintype.equivFin C c,by rw [Equiv.symm_apply_apply]⟩
  · rintro h _ ⟨i,rfl⟩;exact h _

#print axioms at_port
#print axioms holds
end Paper7.PermissionUniversalIndexedCNF
