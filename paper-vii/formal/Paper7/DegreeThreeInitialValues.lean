import Paper7.DegreeThreeInitialNumbers

/-! Numeric successor formulae for the fixed base layout, including
empty variable and clause ranges and the closing wraparound. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Initial
open Base Equiv
variable {n m:ℕ}

theorem variable_end (v:Fin n) (i:Fin 2):
    (ids n m (next (fun _=>0) (variable_ v i))).val=i.val+2*v.val+1:=by
  fin_cases i
  · change (ids n m (next (fun _=>0) (variable_ v 0))).val=0+2*v.val+1
    rw [variable_next,id_variable]
    omega
  · change (ids n m (next (fun _=>0) (variable_ v 1))).val=1+2*v.val+1
    rw [variable_exit]
    unfold afterVariable
    split_ifs with more has
    · rw [id_variable];simp;omega
    · rw [id_clause];simp;have:=v.isLt;omega
    · rw [id_connector];simp;have:=v.isLt;omega

def clauseValue (i:Fin 12):ℕ:=if i=5 then 12 else (clauseNext 0 i).val
theorem clause_end (c:Fin m) (i:Fin 12):
    (ids n m (next (fun _=>0) (clause c i))).val=n*2+(12*c.val+clauseValue i):=by
  by_cases last:i=5
  · subst i
    rw [clause_exit]
    unfold afterClause
    split_ifs with more
    · rw [id_clause]
      simp [clauseValue];omega
    · rw [id_connector]
      simp [clauseValue];have:=c.isLt;omega
  · rw [clause_at _ c i last,id_clause]
    simp [clauseValue,last,Nat.add_comm]

theorem connector_end (i:Fin 3):
    (ids n m (next (fun _=>0) (connector i))).val=
      if i=2 then 0 else n*2+(m*12+i.val+1):=by
  fin_cases i
  · change (ids n m (next (fun _=>0) (connector 0))).val=n*2+(m*12+1)
    rw [show next (n:=n) (m:=m) (fun _=>0) (connector 0)=connector 1 from connector_next _ (0:Fin 2),id_connector]
    rfl
  · change (ids n m (next (fun _=>0) (connector 1))).val=n*2+(m*12+2)
    rw [show next (n:=n) (m:=m) (fun _=>0) (connector 1)=connector 2 from connector_next _ (1:Fin 2),id_connector]
    rfl
  · change (ids n m (next (fun _=>0) (connector 2))).val=0
    rw [connector_last,apply_symm_apply]
    rfl

end Paper7.DegreeThreeHamiltonian.Initial
#print axioms Paper7.DegreeThreeHamiltonian.Initial.variable_end
#print axioms Paper7.DegreeThreeHamiltonian.Initial.clause_end
