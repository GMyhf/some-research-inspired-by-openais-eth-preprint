import Paper7.AlgebraPermissionClausePathSource
import Paper7.AlgebraPermissionDiagonalOrder

/-! Provide the actual public row order to a subdivision instead of
selecting an arbitrary equivalence with a finite ordinal. All physical
literal positions, their signs and their owners commute with the change
of order, and the full soft contraction is identical. -/
namespace Paper7.PermissionExposedOrderedRows
open DefinitionalCNF CNFCloning PermissionUniversalIndexedCNF PermissionUniversalClause
  PermissionUniversalSoft Finset
open scoped Classical BigOperators
variable {C V:Type} (cl:C→Clause V) (id_:C≃Fin r)

def ordered:CNF V:=List.ofFn fun j:Fin r=>cl (id_.symm j)
def order:C≃Fin (ordered cl id_).length:=id_.trans (finCongr List.length_ofFn.symm)
theorem get (c:C):(ordered cl id_)[order cl id_ c]=cl c:=by simp [ordered,order]
def positions:Occ cl≃Position (ordered cl id_):=
  (Equiv.sigmaCongrRight (fun c=>finCongr (congrArg List.length (get cl id_ c).symm))).trans
    (Equiv.sigmaCongrLeft (β:=fun i:Fin (ordered cl id_).length=>Fin (ordered cl id_)[i].length) (order cl id_))
theorem literal (p:Occ cl):(ordered cl id_)[(positions cl id_ p).1][(positions cl id_ p).2]=(cl p.1)[p.2]:=by
  rcases p with ⟨c,j⟩;change (ordered cl id_)[order cl id_ c][j.val]'_=(cl c)[j.val]
  simp only [get]

noncomputable def renumber [Fintype C]:Position (ordered cl id_)≃Position (file cl):=(positions cl id_).symm.trans (ports cl)
theorem original_literal [Fintype C] (e:Position (ordered cl id_)):
    (file cl)[(renumber cl id_ e).1][(renumber cl id_ e).2]=(ordered cl id_)[e.1][e.2]:=by
  let p:Occ cl:=(positions cl id_).symm e
  have pair_:positions cl id_ p=e:=(positions cl id_).apply_symm_apply e
  have atOne:=at_port cl p
  have atTwo:=literal cl id_ p
  rw [pair_] at atTwo
  exact atOne.trans atTwo.symm

theorem degree [Fintype C] (v:V):
    Fintype.card (Fiber (ordered cl id_) v)=Fintype.card (Fiber (file cl) v):=by
  classical
  apply Fintype.card_congr
  apply (renumber cl id_).subtypeEquiv
  intro e
  have h:=congrArg Prod.fst (original_literal cl id_ e)
  change owner (ordered cl id_) e=v ↔ owner (file cl) (renumber cl id_ e)=v
  exact ⟨fun c=>h.trans c,fun c=>h.symm.trans c⟩

theorem weighted [Fintype C] [Fintype V] (Q:Matrix Bool Bool ℤ):
    soft (formula (ordered cl id_)) Q=soft (formula (file cl)) Q:=by
  classical
  rw [PermissionUniversalClause.source,PermissionUniversalClause.source]
  apply sum_congr rfl;intro z _
  calc (∏i:Fin (ordered cl id_).length,clause (ordered cl id_)[i] z Q)=∏c:C,clause (cl c) z Q:=by
        rw [←(order cl id_).prod_comp];simp only [get]
       _=_:=(PermissionClausePathSource.indexed cl z Q).symm

#print axioms original_literal
#print axioms weighted
end Paper7.PermissionExposedOrderedRows
