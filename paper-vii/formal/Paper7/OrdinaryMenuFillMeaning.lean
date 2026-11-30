import Paper7.OrdinaryMenuFillSelect

/-! The read numerical labels are the labels of the same drawn unit
variable at both ports of the created component. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FillFiles.Data
open NativePhysicalSlots SourceFilling
open scoped Classical BigOperators
variable (p:FillFiles.Data) (ev:∀c,Even (∑r,p.L r c))
def written (j:Fin p.fresh)(column_ b:Bool):p.W:=
  if column_ then newCol p.L p.H (p.added.name j)
  else newLeft p.order p.L ev p.H (p.added.name j) b
theorem meaning (j:Fin p.fresh)(column_ b:Bool):
    p.col (unitLabel column_ b ⟨p,j⟩)=written p ev j column_ b:=by
  obtain ⟨v,rfl⟩:=finSumFinEquiv.surjective (show Fin (p.allPairs+p.allFill) from j)
  cases v with
  | inl u=>
    rw [finSumFinEquiv_apply_left]
    have h:(u.castAdd p.allFill).val<p.allPairs:=u.isLt
    unfold unitLabel written
    simp only [dif_pos h,correction]
    cases column_ with
    | true=>rfl
    | false=>
      dsimp only [Bool.false_eq_true,if_false,newLeft,Sum.elim_inl]
      let ix:=p.pairOrdinals u
      have v:=p.matched_row ev ix.1 ix.2 b
      apply Eq.trans _ v.symm
      apply congrArg p.col;apply congrArg (physical _);apply Fin.ext
      change 2*ix.2.val+b.toNat=b.toNat+2*ix.2.val;omega
  | inr u=>
    rw [finSumFinEquiv_apply_right]
    have h:¬(Fin.natAdd p.allPairs u).val<p.allPairs:=by change ¬p.allPairs+u.val<p.allPairs;omega
    have identity:(Fin.natAdd p.allPairs u).val-p.allPairs=u.val:=by change p.allPairs+u.val-p.allPairs=u.val;omega
    unfold unitLabel written
    simp only [dif_neg h,extra]
    have eq_: (⟨(Fin.natAdd p.allPairs u).val-p.allPairs,by rw [identity];exact u.isLt⟩:Fin p.allFill)=u:=Fin.ext identity
    let ix:Fin p.allFill:=⟨(Fin.natAdd p.allPairs u).val-p.allPairs,by rw [identity];exact u.isLt⟩
    change p.col (if column_ then (firstFill ⟨p,ix⟩).1 else (secondFill ⟨p,ix⟩).1)=_
    rw [show ix=u from eq_]
    cases column_ <;>rfl
end Paper7.OrdinaryMenuPublic.FillFiles.Data
#print axioms Paper7.OrdinaryMenuPublic.FillFiles.Data.meaning
