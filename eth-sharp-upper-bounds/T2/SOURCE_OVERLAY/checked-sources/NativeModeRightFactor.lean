import NativeDescriptorRightMeaning

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeDescriptorMonomials
open NativeBalancedBlock

def RightNonempty.variableEmbed (a : RightNonempty) : Fin (a.more+1) ↪ Fin a.b.q.n where
  toFun i := ⟨(a.row i).original,by
    have u : i.val<a.b.varsBlock.hi-a.b.varsBlock.lo :=
      (i.isLt.trans_le a.more_eq.le).trans_le (block_size a.b.varsBlock).le
    unfold RightNonempty.row VarSite.original
    simp only [Fin.coe_cast]
    have h := endpoints a.b.varsBlock
    exact (show a.b.varsBlock.lo+i.val<a.b.varsBlock.hi by omega).trans_le h.2⟩
  inj' i j h := by
    apply Fin.ext
    have t := congrArg Fin.val h
    change a.b.varsBlock.lo+i.val=a.b.varsBlock.lo+j.val at t
    omega

def RightNonempty.originalVar (a : RightNonempty) (r : Fin (rightGroupOrdered a.b).length) :=
  ((rightGroupOrdered a.b).get r).2

theorem right_embeds_original (a : RightNonempty) (r : Fin (rightGroupOrdered a.b).length) :
    a.variableEmbed (a.v r)=a.originalVar r := by
  apply Fin.ext
  exact ((local_fiber_eq a (a.v r) r).mp rfl).symm

theorem native_selected_variables (a : RightNonempty) (S : Finset (Fin (rightGroupOrdered a.b).length)) :
    (S.image a.v).map a.variableEmbed=S.image a.originalVar := by
  ext j
  constructor
  · intro h
    obtain ⟨v,hv,hj⟩ := Finset.mem_map.mp h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨r,hr,(right_embeds_original a r).symm.trans hj⟩
  · intro h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_map.mpr ⟨a.v r,Finset.mem_image_of_mem _ hr,right_embeds_original a r⟩

/-- The native variable-side support tariff counts distinct actual
variables, not incident edges or independent endpoint labels. -/
theorem right_card_exact (a : RightNonempty) (S : Finset (Fin (rightGroupOrdered a.b).length)) :
    (S.image a.v).card=(S.image a.originalVar).card := by
  rw [←native_selected_variables,Finset.card_map]

#print axioms right_embeds_original
#print axioms native_selected_variables
#print axioms right_card_exact
end SharpETH.Compact.NativeDescriptorMonomials
