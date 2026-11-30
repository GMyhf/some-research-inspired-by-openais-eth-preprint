import Paper7.AlgebraPermissionClauseSubdivision

/-! Group the actual ordinary clause list into its terminal rows and
its private binary rows, preserving signs and every internal spin. -/
namespace Paper7.PermissionClausePathRows
open Finset DefinitionalCNF CNFCloning SourceHost SourceFormula CNFPortNetwork PermissionClausePath
  PermissionClauseSubdivision PermissionUniversalClause PermissionUniversalPath
open scoped Classical BigOperators
variable {V:Type} (F:CNF V)

def state {n:ℕ} (z:V→Bool) (s:Position F→Fin n→Bool):Var F n→Bool:=
  Sum.elim z (fun p=>s p.1 p.2)

theorem at_vertex {n:ℕ} (z:V→Bool) (s:Position F→Fin n→Bool) (e:Position F) (j:Fin (n+1)):
    state F z s (vertex F e j)=Fin.cons (α:=fun _=>Bool) (z (owner F e)) (s e) j:=by
  refine Fin.cases ?_ (fun t=>?_) j <;> simp [vertex,state]

noncomputable def truth (y:Position F→Bool):ℤ:=∏c:Fin F.length,clauseTable (R:=ℤ) F c (fun e=>y e.val)

theorem boundary_product (x:Position F→Bool) (Q:M):
    (∏c:Fin F.length,boundary F[c] (fun j=>x ⟨c,j⟩) Q)=
    ∑y:Position F→Bool,truth F y*∏e:Position F,Q (x e) (y e):=by
  unfold boundary;rw [Fintype.prod_sum]
  rw [←(rows F).symm.sum_comp]
  apply sum_congr rfl;intro y _
  rw [prod_mul_distrib];unfold truth
  rw [Fintype.prod_sigma];rfl

theorem fixed {n:ℕ} (l:Fin n→Fin 3) (z:V→Bool) (s:Position F→Fin n→Bool):
    (∏c:Index F n,clause (clauseList F l c) (state F z s) mat)=
    ∑y:Position F→Bool,truth F y*∏e:Position F,weight l (z (owner F e)) (s e) (y e):=by
  rw [Fintype.prod_sum_type]
  change (∏c:Fin F.length,clause (renamed F[c] _) _ mat)*(∏p:Position F×Fin n,clause (PermissionClauseTransfer.row _ _ _) _ mat)=_
  simp_rw [renamed_value,at_vertex,PermissionClauseTransfer.actual,PermissionClauseTransfer.symmetric]
  rw [boundary_product F (fun e=>Fin.cons (α:=fun _=>Bool) (z (owner F e)) (s e) (Fin.last n)) mat,Fintype.prod_prod_type,sum_mul]
  apply sum_congr rfl;intro y _
  rw [mul_assoc,←prod_mul_distrib];congr 1
  apply prod_congr rfl;intro e _
  unfold weight
  rw [mul_comm];congr 1;apply prod_congr rfl;intro j _
  rw [at_vertex];rfl

#print axioms boundary_product
#print axioms fixed
end Paper7.PermissionClausePathRows
