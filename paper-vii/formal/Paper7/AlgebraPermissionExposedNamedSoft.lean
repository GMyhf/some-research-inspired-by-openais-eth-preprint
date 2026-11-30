import Paper7.AlgebraPermissionExposedTrimmedRecords
import Paper7.AlgebraPermissionExposedOrderedReplies

/-! The standard compact variable pointers name exactly the same
contraction as the original nonreflected chronological query, for
every matrix and every assignment, including negative entries. -/
namespace Paper7.PermissionExposedNamedSoft
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedUsed PermissionExposedTrimmedRecords
  PermissionExposedPathLetters PermissionExposedOrderedPath PermissionExposedOrderedRows PermissionExposedPathFields
  PermissionClauseSubdivision PermissionUniversalClause PermissionUniversalSoft PermissionTransferRank Finset
open scoped Classical BigOperators

def clauseMap (f:V→W) (D:Clause V):Clause W:=D.map fun p=>(f p.1,p.2)
theorem one (f:V→W) (D:Clause V) (x:W→Bool) (Q:Matrix Bool Bool ℤ):
    clause (clauseMap f D) x Q=clause D (x∘f) Q:=by
  have map_:clauseMap f D=renamed D (fun j=>f D[j].1):=by
    apply List.ext_getElem (by simp [clauseMap,renamed]);intro j hj hk
    simp only [clauseMap,List.getElem_map,renamed,List.getElem_ofFn];rfl
  rw [map_,renamed_value];rfl

theorem equivariant {V W:Type} [Fintype V] [Fintype W] (G:CNF V) (e:V≃W) (Q:Matrix Bool Bool ℤ):
    soft (PermissionUniversalSoft.formula (rename e G)) Q=soft (PermissionUniversalSoft.formula G) Q:=by
  classical
  rw [PermissionUniversalClause.source,PermissionUniversalClause.source]
  let assn:=e.arrowCongr (Equiv.refl Bool)
  let rows_:Fin G.length≃Fin (rename e G).length:=finCongr (show G.length=(rename e G).length by simp [rename])
  rw [←assn.sum_comp]
  apply sum_congr rfl;intro x _
  rw [←rows_.prod_comp]
  apply prod_congr rfl;intro c _
  have record:(rename e G)[rows_ c]=clauseMap e G[c]:=by
    change (G.map (clauseMap e))[c.val]'_=clauseMap e G[c];rw [List.getElem_map];rfl
  rw [record,one]
  have input:assn x∘e=x:=by funext i;simp [assn]
  rw [input]

theorem word_eval {α:Type*} (f:(k:ℕ)→(Fin k→Fin 3)→α) (x y z:ℕ):
    f (length x y z) (ray x y z)=f (PermissionClausePath.letters x y z).length (fun j=>(PermissionClausePath.letters x y z)[j]):=by
  have congr_ (a b:ℕ) (p:Fin a→Fin 3) (q:Fin b→Fin 3) (ab:a=b) (eq:∀i:Fin a,q (Fin.cast ab i)=p i):f a p=f b q:=by
    subst b
    have same:q=p:=funext eq
    rw [same]
  apply congr_ _ _ _ _ (word_length x y z).symm
  intro i
  exact at_index x y z (Fin.cast (word_length x y z).symm i)

theorem value {n:ℕ} (F:CNF (Fin n)) (u:Sample (Fintype.card (Position F))) (Q:Matrix Bool Bool ℤ):
    soft (PermissionUniversalSoft.formula (PermissionExposedTrimmedRecords.formula F u.1.val u.2.1.val u.2.2.val)) Q=
    soft (PermissionUniversalSoft.formula (PermissionExposedOrderedReplies.query_ F u)) Q:=by
  let G:=trimmed F;let x:=u.1.val;let y:=u.2.1.val;let z:=u.2.2.val
  rw [PermissionExposedTrimmedRecords.formula,code,equivariant]
  exact word_eval (fun _ p=>soft (PermissionUniversalSoft.formula (PermissionExposedOrderedPath.actual G p)) Q) x y z

#print axioms equivariant
#print axioms value
end Paper7.PermissionExposedNamedSoft
