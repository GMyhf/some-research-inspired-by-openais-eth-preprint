import Paper7.AlgebraPermissionClausePathRows

/-! The soft response of the generated ordinary CNF is the contraction
of the unmodified source against the ordered transfer product. -/
namespace Paper7.PermissionClausePathSource
open Finset DefinitionalCNF CNFCloning SourceHost SourceFormula CNFPortNetwork PermissionClausePath
  PermissionClauseSubdivision PermissionClausePathRows PermissionUniversalClause PermissionUniversalPath
  PermissionUniversalSoft PermissionUniversalIndexedCNF
open scoped Classical BigOperators
variable {V:Type} [Fintype V] (F:CNF V)

def assignments (n:ℕ):((V→Bool)×(Position F→Fin n→Bool))≃(Var F n→Bool):=
  ((Equiv.refl _).prodCongr (Equiv.curry (Position F) (Fin n) Bool).symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm

theorem indexed {C W:Type} [Fintype C] [Fintype W] (D:C→Clause W) (x:W→Bool) (Q:M):
    (∏i:Fin (file D).length,clause (file D)[i] x Q)=∏c:C,clause (D c) x Q:=by
  rw [←(row D).prod_comp];simp only [at_row]

theorem original {n:ℕ} (l:Fin n→Fin 3):
    soft (formula (PermissionClauseSubdivision.actual F l)) mat=soft (formula F) (mat*product (List.ofFn l)):=by
  classical
  let Q:=mat*product (List.ofFn l)
  rw [PermissionUniversalClause.source,PermissionUniversalClause.source]
  let f (x:Var F n→Bool):ℤ:=∏c:Fin (PermissionClauseSubdivision.actual F l).length,clause (PermissionClauseSubdivision.actual F l)[c] x mat
  calc _=∑p:(V→Bool)×(Position F→Fin n→Bool),f (assignments F n p):=by
         convert ((assignments F n).sum_comp f).symm using 1
         apply sum_congr _ (fun _ _=>rfl);ext;simp
       _=_:=by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl;intro z _
        calc
          _=∑s:Position F→Fin n→Bool,∑y:Position F→Bool,truth F y*∏e,weight l (z (owner F e)) (s e) (y e):=by
            apply sum_congr rfl;intro s _
            change (∏c:Fin (file (clauseList F l)).length,clause _ (state F z s) mat)=_
            exact (indexed (clauseList F l) (state F z s) mat).trans (fixed F l z s)
          _=∑y:Position F→Bool,truth F y*∏e,Q (z (owner F e)) (y e):=by
            rw [sum_comm];apply sum_congr rfl;intro y _;rw [←mul_sum];congr 1
            calc (∑s:Position F→Fin n→Bool,∏e,weight l (z (owner F e)) (s e) (y e))
                =∏e,∑t:Fin n→Bool,weight l (z (owner F e)) t (y e):=by rw [Fintype.prod_sum]
              _=_:=by simp only [contract,Q]
          _=_:=sum_clause F Q z
theorem query (k₀ k₁ k₂:ℕ):
    let L:=letters k₀ k₁ k₂
    soft (formula (PermissionClauseSubdivision.actual F (fun j:Fin L.length=>L[j]))) mat=
      soft (formula F) (mat*PermissionClauseTransfer.transfer 0^(2*k₀)*PermissionClauseTransfer.transfer 1^(2*k₁)*PermissionClauseTransfer.transfer 2^(2*k₂)):=by
  dsimp only
  rw [original]
  have eq:List.ofFn (fun j:Fin (letters k₀ k₁ k₂).length=>(letters k₀ k₁ k₂)[j])=letters k₀ k₁ k₂:=List.ofFn_getElem _
  rw [eq,grid]

#print axioms original
#print axioms query
end Paper7.PermissionClausePathSource
