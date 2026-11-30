import Paper7.GlobalParityChronologicalRanks

/-! Roots occupy the declaration prefix; each occurrence then has its
own original flattened position. The second clone uses the flattened
position directly. These public identities specify all output row orders. -/
noncomputable section
namespace Paper7.GlobalParityChronologicalNames
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityChronologicalRanks
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
def put (p:Position F):Clone F:=⟨owner F p,(order F (owner F p) ⟨p,rfl⟩).succ⟩
def read_ (c:Clone F):V⊕Position F:=Fin.cases (.inl c.1) (fun j=>.inr (((order F c.1).symm j).val)) c.2
omit [Fintype V] in
theorem read_put (p:Position F):read_ F (put F p)=.inr p:=by simp [read_,put]
omit [Fintype V] in
theorem put_read (c:Clone F):(read_ F c).elim (root F) (put F)=c:=by
  rcases c with ⟨v,j⟩;refine Fin.cases ?_ (fun k=>?_) j
  · rfl
  · change put F ((order F v).symm k).val=⟨v,k.succ⟩
    generalize he:(order F v).symm k=p
    have named:order F v p=k:=by rw [←he,Equiv.apply_symm_apply]
    rcases p with ⟨p,hp⟩;subst v
    unfold put;congr 1;exact congrArg Fin.succ named
def sites:(V⊕Position F)≃Clone F where
  toFun:=Sum.elim (root F) (put F)
  invFun:=read_ F
  left_inv x:=by cases x with | inl _=>rfl | inr p=>exact read_put F p
  right_inv:=put_read F
def first_ (v:V≃Fin n):Clone F≃Fin (n+total F):=(sites F).symm.trans ((v.sumCongr (numbering F)).trans finSumFinEquiv)
def sameLength {A:Type} [Fintype A] (u:A≃Fin n):n=Fintype.card A:=((Fintype.card_congr u).trans (Fintype.card_fin _)).symm
def firstOrder (v:V≃Fin n):GlobalParityCloneOrders.Order F:=
  ⟨order F,(first_ F v).trans (finCongr (sameLength (first_ F v)))⟩
omit [Fintype V] in
theorem root_id (v:V≃Fin n) (a:V):(first_ F v (root F a)).val=(v a).val:=rfl
theorem occ_id (v:V≃Fin n) (p:Position F):(first_ F v (GlobalParityCloneOrders.at_ F (firstOrder F v) p)).val=n+(numbering F p).val:=by
  change (finSumFinEquiv ((v.sumCongr (numbering F)) (read_ F (put F p)))).val=_
  rw [read_put];rfl
def second_:Position F≃OccurrenceCycle.Copy F:=
  (Equiv.sigmaFiberEquiv (owner F)).symm.trans (Equiv.sigmaCongrRight (order F))
def secondIds:OccurrenceCycle.Copy F≃Fin (total F):=(second_ F).symm.trans (numbering F)
def secondOrder:GlobalParityOrderedOccurrence.Order F:=
  ⟨order F,(secondIds F).trans (finCongr (sameLength (secondIds F)))⟩
theorem second_id (p:Position F):secondIds F (GlobalParityOrderedOccurrence.name_ F (secondOrder F) p)=numbering F p:=by
  change numbering F ((second_ F).symm (second_ F p))=_;rw [Equiv.symm_apply_apply]
#print axioms root_id
#print axioms occ_id
#print axioms second_id
end Paper7.GlobalParityChronologicalNames
end
