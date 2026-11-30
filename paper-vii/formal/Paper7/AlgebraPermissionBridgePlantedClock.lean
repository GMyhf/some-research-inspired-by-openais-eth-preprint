import Paper7.AlgebraPermissionPlantedCut

/-! The vertices of the arbitrary graph occupy the consecutive clock values
one through its size. Every enabled edge outside those vertices follows
the explicit order through the two reserved endpoints and the trailer. -/
namespace Paper7.PermissionBridgePlantedClock
open Finset CycleCompletion HamiltonianClock PermissionPlantedOrder PermissionPlantedCut
open scoped Classical

variable {X U Z:Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U] [Fintype Z]
  (p:Spanning X)(s t:X)(h:Spanning U)(y:U)(close:p.val t=s)

noncomputable def transported (e:Node X U≃Z):Spanning Z:=
  ⟨e.permCongr (perm p s t h y close),relabel e (spans p s t h y close)⟩

omit [Fintype Z] in
theorem step (e:Node X U≃Z)(i:Node X U):
    (transported p s t h y close e).val (e i)=e (next p s t h y i):=by
  simp only [transported,Equiv.permCongr_apply,Equiv.symm_apply_apply];rfl

theorem time (e:Node X U≃Z)(i:Node X U):
    let f:=transported p s t h y close e
    position f.val (e entry) f.property (e i)=clock p s h y i:=by
  let f:=transported p s t h y close e
  let C:=fun z=>clock p s h y (e.symm z)
  have legal:Legal f.val (e entry) C:=by
    refine ⟨by simp [C,clock],?_⟩
    intro z ne;obtain ⟨j,rfl⟩:=e.surjective z
    have avoid:next p s t h y j≠entry:=fun eq=>ne ((step p s t h y close e j).trans (congrArg e eq))
    change clock p s h y (e.symm (f.val (e j)))=clock p s h y (e.symm (e j))+1
    rw [show f.val (e j)=_ from step p s t h y close e j,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (clock_legal p s t h y close).2 j avoid
  simpa only [C,Equiv.symm_apply_apply] using (congrFun (clock_unique f.val (e entry) f.property C legal) (e i)).symm

omit [DecidableEq X] [DecidableEq U] in
theorem window (i:Node X U): (∃v,i=core v) ↔ 1≤clock p s h y i ∧ clock p s h y i≤Fintype.card X:=by
  rcases i with b|(x|j)
  · cases b <;> simp [clock,core];omega
  · have lt_:=position_lt p.val s p.property x
    exact iff_of_true ⟨x,rfl⟩ (by change 1≤1+position p.val s p.property x ∧ 1+position p.val s p.property x≤Fintype.card X;omega)
  · simp [clock,core];omega

omit [Fintype X] [Fintype U] in
theorem edge_form (J:X→X→Prop)(i v:Node X U)(edge:edges J s t h y i v):
    ((∃x,i=core x) ∧ (∃x,v=core x)) ∨ i≠exit ∧ v=next p s t h y i:=by
  rcases i with b|(x|j)
  · cases b
    · exact Or.inr ⟨by simp [exit],edge⟩
    · exact edge.elim
  · rcases (edge : (_ ∨ _)) with ⟨q,rfl,_⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    · exact Or.inr ⟨by simp [exit],by simp [next]⟩
  · right;refine ⟨by simp [exit],?_⟩
    by_cases eq:j=y <;> simpa [edges,next,eq] using edge

#print axioms time
#print axioms window
#print axioms edge_form
end Paper7.PermissionBridgePlantedClock
