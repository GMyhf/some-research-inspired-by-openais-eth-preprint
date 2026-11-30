import Paper7.AlgebraPermissionUniversalFormula

/-! The original CNF soft contraction decomposes into signed clause
weights after summing the variable copy tensors. This also covers
unused declared variables. -/
namespace Paper7.PermissionUniversalClause
open Finset DefinitionalCNF CNFCloning SourceFormula SourceHost CNFPortNetwork PermissionUniversalSoft
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V]

def ok (C:Clause V) (y:Fin C.length→Bool):Bool:=
  (List.ofFn (fun j:Fin C.length=>if C[j].2 then y j else !(y j))).any id

noncomputable def clause (C:Clause V) (z:V→Bool) (Q:Matrix Bool Bool ℤ):ℤ:=
  ∑y:Fin C.length→Bool,(if ok C y then (1:ℤ) else 0)*∏j:Fin C.length,Q (z C[j].1) (y j)

def rows (F:CNF V):(Position F→Bool) ≃ ((c:Fin F.length)→Fin F[c].length→Bool) where
  toFun y c j:=y ⟨c,j⟩
  invFun y e:=y e.1 e.2
  left_inv _:=rfl
  right_inv _:=rfl

omit [Fintype V] in
theorem sum_clause (F:CNF V) (Q:Matrix Bool Bool ℤ) (z:V→Bool):
    (∑y:Position F→Bool,(∏c,clauseTable (R:=ℤ) F c (fun e=>y e.val))*
      ∏e:Position F,Q (z (owner F e)) (y e))=∏c:Fin F.length,clause F[c] z Q:=by
  classical
  unfold clause;rw [Fintype.prod_sum]
  let f (y:Position F→Bool):ℤ:=(∏c,clauseTable (R:=ℤ) F c (fun e=>y e.val))*∏e:Position F,Q (z (owner F e)) (y e)
  calc _=∑y:((c:Fin F.length)→Fin F[c].length→Bool),f ((rows F).symm y):=by
         convert ((rows F).symm.sum_comp f).symm using 1
       _=_:=by
         apply sum_congr rfl;intro y _;rw [prod_mul_distrib]
         change (∏c,clauseTable (R:=ℤ) F c (fun e=>((rows F).symm y) e.val))*(∏e:Position F,Q (z (owner F e)) (((rows F).symm y) e))=_
         rw [Fintype.prod_sigma];rfl

set_option maxHeartbeats 1400000 in
theorem source (F:CNF V) (Q:Matrix Bool Bool ℤ):
    soft (formula F) Q=∑z:V→Bool,∏c:Fin F.length,clause F[c] z Q:=by
  classical
  let A (x:Position F→Bool):ℤ:=∏v,WireCopies.table (owner F) (fun _ _=>(1:ℤ)) v (fun e=>x e.val)
  let B (y:Position F→Bool):ℤ:=∏c,clauseTable (R:=ℤ) F c (fun e=>y e.val)
  let f (q:Position F×Bool→Bool):ℤ:=formula F q*∏e,Q (q (e,false)) (q (e,true))
  calc
    _=∑q:(Position F→Bool)×(Position F→Bool),f ((twoSides _).symm q):=by
      convert ((twoSides (Position F)).symm.sum_comp f).symm using 1
      unfold soft;dsimp only [f];congr 1;ext z;simp
    _=∑y:Position F→Bool,∑x:Position F→Bool,A x*(B y*∏e,Q (x e) (y e)):=by
      rw [Fintype.sum_prod_type,sum_comm];apply sum_congr rfl;intro y _;apply sum_congr rfl;intro x _
      dsimp only [f,formula];rw [Fintype.prod_sum_type];change A x*B y*(∏e,Q (x e) (y e))=_;ring
    _=∑y:Position F→Bool,∑z:V→Bool,B y*∏e,Q (z (owner F e)) (y e):=by
      apply sum_congr rfl;intro y _
      have eq:=WireCopies.contraction (owner F) (fun _ _=>(1:ℤ)) (fun x=>B y*∏e,Q (x e) (y e))
      simp only [prod_const_one,one_mul] at eq
      apply Eq.trans _ eq;apply sum_congr
      · ext x;simp
      · intro x _;rfl
    _=_:=by rw [sum_comm];exact sum_congr rfl (fun z _=>sum_clause F Q z)

#print axioms sum_clause
#print axioms source
end Paper7.PermissionUniversalClause
