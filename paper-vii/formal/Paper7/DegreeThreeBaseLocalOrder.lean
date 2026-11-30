import Paper7.DegreeThreeBaseOrder

/-! Finite successor tables for all three literal clause paths. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv

def clauseNext (j:Fin 3):Fin 12→Fin 12:=match j.val with
  | 0=>![6,2,3,4,5,0,11,1,7,8,9,10]
  | 1=>![1,2,8,4,5,0,11,6,7,3,9,10]
  | _=>![1,2,3,4,10,0,11,6,7,8,9,5]

theorem next_order (j:Fin 3) (i:Fin 11):
    clauseNext j (clauseOrder j i.castSucc)=clauseOrder j i.succ:=by
  fin_cases j <;>fin_cases i <;>rfl

variable {n m:ℕ}
theorem clause_at (choice:Fin m→Fin 3) (c:Fin m) (i:Fin 12) (not_last:i≠5):
    next (n:=n) choice (clause c i)=clause c (clauseNext (choice c) i):=by
  let k:Fin 12:=(clauseOrder (choice c)).symm i
  have small:k.val<11:=by
    have h:k.val<12:=k.isLt
    have ne:k≠11:=by
      intro eq
      have same:=congrArg (clauseOrder (choice c)) eq
      change clauseOrder (choice c) ((clauseOrder (choice c)).symm i)=clauseOrder (choice c) 11 at same
      rw [apply_symm_apply,order_last] at same
      exact not_last same
    have nv:k.val≠11:=fun eq=>ne (Fin.ext eq)
    omega
  let j:Fin 11:=⟨k.val,small⟩
  have same:clauseOrder (choice c) j.castSucc=i:=by
    exact (clauseOrder (choice c)).apply_symm_apply i
  rw [←same,next_order]
  exact clause_next choice c j

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.clause_at
