import Paper7.AlgebraPermissionPlantedCut

/-! An explicit five-part Boolean description of the planted graph is
exactly the image of the original entry/core/trailer/exit path gadget.
The statement is independent of how its actual labels were computed. -/
namespace Paper7.PermissionCoreOrdinary.ImageEdges
open PermissionPlantedOrder PermissionPlantedCut CycleCompletion
open scoped Classical

variable {X U V:Type} [DecidableEq U]
  (J:X→X→Prop) (s t:X) (h:Spanning U) (cut:U)
  (A D:V) (f:X→V) (u:U→V)

def label:Node X U→V
  | .inl false=>A
  | .inl true=>D
  | .inr (.inl x)=>f x
  | .inr (.inr j)=>u j

theorem expanded (x y:V):
    (∃a b:Node X U,label A D f u a=x ∧ label A D f u b=y ∧ edges J s t h cut a b) ↔
      (x=A ∧ y=f s) ∨ (∃i j,f i=x ∧ f j=y ∧ J i j) ∨
      (x=f t ∧ y=u (h.val cut)) ∨
      (∃j,j≠cut ∧ u j=x ∧ u (h.val j)=y) ∨ (x=u cut ∧ y=D):=by
  constructor
  · rintro ⟨a,b,ax,by_,edge⟩
    rcases a with bb|(i|j)
    · cases bb
      · change b=core s at edge
        subst b
        exact Or.inl ⟨ax.symm,by_.symm⟩
      · exact edge.elim
    · rcases edge with ⟨k,rfl,allowed⟩|⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨i,k,ax,by_,allowed⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ax.symm,by_.symm⟩))
    · by_cases same:j=cut
      · subst j
        have eq:b=exit:=(if_pos rfl).mp edge
        subst b
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ax.symm,by_.symm⟩)))
      · have eq:b=trail (h.val j):=(if_neg same).mp edge
        subst b
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j,same,ax,by_⟩)))
  · rintro (⟨rfl,rfl⟩|⟨i,j,ix,jy,allowed⟩|⟨rfl,rfl⟩|⟨j,ne,jx,jy⟩|⟨rfl,rfl⟩)
    · exact ⟨entry,core s,rfl,rfl,rfl⟩
    · exact ⟨core i,core j,ix,jy,Or.inl ⟨j,rfl,allowed⟩⟩
    · exact ⟨core t,trail (h.val cut),rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩
    · exact ⟨trail j,trail (h.val j),jx,jy,(if_neg ne).mpr rfl⟩
    · exact ⟨trail cut,exit,rfl,rfl,(if_pos rfl).mpr rfl⟩

theorem at_labels (injective:Function.Injective (label A D f u)) (a b:Node X U):
    (∃i j:Node X U,label A D f u i=label A D f u a ∧
      label A D f u j=label A D f u b ∧ edges J s t h cut i j) ↔ edges J s t h cut a b:=by
  constructor
  · rintro ⟨i,j,hi,hj,e⟩
    have aa:i=a:=injective hi
    have bb:j=b:=injective hj
    exact aa ▸ bb ▸ e
  · intro e
    exact ⟨a,b,rfl,rfl,e⟩

end Paper7.PermissionCoreOrdinary.ImageEdges
#print axioms Paper7.PermissionCoreOrdinary.ImageEdges.expanded
