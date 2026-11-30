import Paper7.AlgebraPermissionExposedOrderedRows
import Paper7.AlgebraPermissionExposedGreedyGeometry
import Paper7.AlgebraPermissionExposedOriginal

/-! Subdivision rows and temporary variables have explicit physical
ordinals: original clause first, then original occurrence in file
order, then its path index. The resulting ordinary CNF has the
original negative-one response and all previously proved degree bounds. -/
namespace Paper7.PermissionExposedOrderedPath
open DefinitionalCNF CNFCloning PermissionExposedOrderedRows PermissionClauseSubdivision
  PermissionUniversalIndexedCNF PermissionExposedOriginal PermissionExposedGeometry
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} (F:CNF V) {s k:ℕ}

def wirePairs (k:ℕ):Position F×Fin k≃Fin (PermissionDiagonalOrder.total F*k):=
  ((PermissionDiagonalOrder.numbering F).prodCongr (Equiv.refl _)).trans finProdFinEquiv
def rowIds (k:ℕ):Index F k≃Fin (F.length+PermissionDiagonalOrder.total F*k):=
  ((Equiv.refl _).sumCongr (wirePairs F k)).trans finSumFinEquiv
def varIds (id_:V≃Fin s) (k:ℕ):Var F k≃Fin (s+PermissionDiagonalOrder.total F*k):=
  (id_.sumCongr (wirePairs F k)).trans finSumFinEquiv

theorem record_address (e:Position F) (j:Fin k):
    ((rowIds F k) (.inr (e,j))).val=F.length+j.val+k*(PermissionDiagonalOrder.numbering F e).val:=by
  change F.length+(j.val+k*(PermissionDiagonalOrder.numbering F e).val)=_;omega
theorem old_address (c:Fin F.length):((rowIds F k) (.inl c)).val=c.val:=rfl
theorem variable_address (id_:V≃Fin s) (e:Position F) (j:Fin k):
    ((varIds F id_ k) (.inr (e,j))).val=s+j.val+k*(PermissionDiagonalOrder.numbering F e).val:=by
  change s+(j.val+k*(PermissionDiagonalOrder.numbering F e).val)=_;omega
theorem original_address (id_:V≃Fin s) (v:V):((varIds F id_ k) (.inl v)).val=(id_ v).val:=rfl

def actual {k:ℕ} (p:Fin k→Fin 3):CNF (Var F k):=ordered (clauseList F p) (rowIds F k)
theorem width {k:ℕ} (p:Fin k→Fin 3) (three:∀C∈F,C.length≤3):∀C∈actual F p,C.length≤3:=by
  intro C member
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp member
  generalize (rowIds F k).symm j=i
  rcases i with c|⟨_,_⟩
  · simpa only [clauseList,renamed,List.length_ofFn] using three F[c] (List.getElem_mem c.isLt)
  · change 2≤3;decide

theorem bounded {k:ℕ} (p:Fin k→Fin 3) (small:∀v,Fintype.card (Fiber F v)≤3):
    ∀x,Fintype.card (Fiber (actual F p) x)≤3:=by
  intro x;rw [show Fintype.card (Fiber (actual F p) x)=Fintype.card (Fiber (PermissionClauseSubdivision.actual F p) x) from degree (clauseList F p) _ x]
  rcases x with v|⟨e,j⟩
  · rw [PermissionClauseDegrees.occurrence];exact small v
  · rw [PermissionClauseDegrees.fresh];decide

variable [Fintype V]
noncomputable def ids (id_:V≃Fin s) (k:ℕ):Var F k≃Fin (Fintype.card (Var F k)):=
  (varIds F id_ k).trans (finCongr ((Fintype.card_fin _).symm.trans (Fintype.card_congr (varIds F id_ k)).symm))
noncomputable def layout (id_:V≃Fin s) (k:ℕ) (p:Fin k→Fin 3) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀C∈F,C.length≤3):=
  PermissionExposedGreedyGeometry.geometry (actual F p) (ids F id_ k) (bounded F p small) (width F p three)

omit [Fintype V] in
theorem used (old:Function.Surjective (owner F)) (u:PermissionTransferRank.Sample (Fintype.card (Position F))):
    Function.Surjective (owner (actual F (path F u))):=by
  intro x
  obtain ⟨e,h⟩:=used_query F old u x
  let C:=clauseList F (path F u);let ids_:=rowIds F (lettersOf F u).length
  obtain ⟨j,eq⟩:=(renumber C ids_).surjective e
  have lit:=congrArg Prod.fst (original_literal C ids_ j)
  change owner (query F u) (renumber C ids_ j)=owner (actual F (path F u)) j at lit
  rw [eq] at lit;exact ⟨j,lit.symm.trans h⟩

theorem at_point (u:PermissionTransferRank.Sample (Fintype.card (Position F))) (g:Geometry (actual F (path F u)))
    (pol:ExposureSeats.Units g.slot→Bool) (old:Function.Surjective (owner F)) (n p H dt:ℕ):
    PermissionExposedRun.value (actual F (path F u)) g pol n p H dt=
      PermissionUniversalSoft.soft (PermissionUniversalSoft.formula F) (PermissionTransferResponse.integer u):=by
  exact (PermissionExposedRun.physical _ g pol (used F old u) n p H dt).trans
    ((weighted (clauseList F (path F u)) _ _).trans (PermissionClausePathSource.query F u.1.val u.2.1.val u.2.2.val))

#print axioms record_address
#print axioms layout
#print axioms at_point
end Paper7.PermissionExposedOrderedPath
