import Paper7.AlgebraPermissionBridgeFamilies

/-! A ring may contain complete endpoint blocks of arbitrary size.
The labels and ports in this theorem only witness membership in the
family; the executable terminal still gets solely the original graph. -/
namespace Paper7.PermissionBridgeBlocks
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeLayout PermissionBridgeTerminal
open scoped Classical

variable {V:Type} [Fintype V] [LinearOrder V] {n:ℕ} (G:Graph V) (root:V)
  (group:V→Fin (n+2)) (start ends:Fin (n+2)→V)
  (atStart:∀i,group (start i)=i) (atEnd:∀i,group (ends i)=i)
  (links:∀x y,G x y=true→group x=group y ∨
    (x=ends (group x) ∧ y=start (group y) ∧ group y=finRotate (n+2) (group x)))

def label (group:V→Fin (n+2))(x:V):ℕ:=(group x).val

include atStart atEnd in
omit [Fintype V] in
theorem same (x y:V) (h:group x=group y):
    delete G (ends (Fin.last (n+1))) (start 0) x y=G x y:=by
  have no:¬(x=ends (Fin.last (n+1)) ∧ y=start 0):=by
    rintro ⟨rfl,rfl⟩;rw [atEnd,atStart] at h;have :=congrArg Fin.val h;simp at this
  simp [delete,no]

include links in
omit [Fintype V] in
theorem forward {x y:V} (arc:delete G (ends (Fin.last (n+1))) (start 0) x y=true) (ne:group x≠group y):
    (group y).val=(group x).val+1 ∧ x=ends (group x) ∧ y=start (group y):=by
  simp only [delete,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at arc
  obtain ⟨tail,head,step⟩:=(links x y arc.1).resolve_left ne
  have last:group x≠Fin.last (n+1):=by
    intro eq;apply arc.2;refine ⟨tail.trans (congrArg ends eq),head.trans (congrArg start ?_)⟩
    rw [step,eq,finRotate_last]
  exact ⟨(congrArg Fin.val step).trans (coe_finRotate_of_ne_last last),tail,head⟩

include links in
omit [Fintype V] in
theorem threshold (t:ℕ) (x y z w:V) (l:label group x≤t) (h:t<label group y)
    (q:label group z≤t) (r:t<label group w)
    (arc1:shadow (delete G (ends (Fin.last (n+1))) (start 0)) x y=true)
    (arc2:shadow (delete G (ends (Fin.last (n+1))) (start 0)) z w=true):x=z ∧ y=w:=by
  let D:=delete G (ends (Fin.last (n+1))) (start 0)
  have direction(x y:V)(lt_:(group x).val<(group y).val)(edge:shadow D x y=true):
      (group y).val=(group x).val+1 ∧ x=ends (group x) ∧ y=start (group y):=by
    rcases (show D x y=true ∨ D y x=true from by simpa [shadow] using edge) with direct|back
    · exact forward G group start ends links direct (fun eq=>by rw [eq] at lt_;omega)
    · have rev:=forward G group start ends links back (fun eq=>by rw [eq] at lt_;omega)
      omega
  change (group x).val≤t at l;change t<(group y).val at h;change (group z).val≤t at q;change t<(group w).val at r
  obtain ⟨xy,lx,ly⟩:=direction x y (by omega) arc1
  obtain ⟨zw,lz,lw⟩:=direction z w (by omega) arc2
  exact ⟨lx.trans ((congrArg ends (Fin.ext (by omega : (group x).val=(group z).val))).trans lz.symm),
    ly.trans ((congrArg start (Fin.ext (by omega : (group y).val=(group w).val))).trans lw.symm)⟩


include atStart atEnd in
omit [Fintype V] in
def layer (j:ℕ) (P:Layer G (label group) j):
    Layer (delete G (ends (Fin.last (n+1))) (start 0)) (label group) j:=by
  have eq(x y:V)(hx:label group x=j)(hy:label group y=j):
      delete G (ends (Fin.last (n+1))) (start 0) x y=G x y:=
    same G group start ends atStart atEnd x y (Fin.ext (hx.trans hy.symm))
  exact ⟨P.first,P.last,fun x y hx hy b=>(eq x y hx hy).trans (P.noIncoming x y hx hy b),
    fun x y hx hy b=>(eq x y hx hy).trans (P.noOutgoing x y hx hy b),
    fun x y hx hy ne l f h=>(eq x y hx hy).trans (P.internal x y hx hy ne l f h)⟩

include atStart atEnd links in
theorem terminal (connect:G (ends (Fin.last (n+1))) (start 0)=true)
    (blocks:∀j,Small (label group) j ∨ Nonempty (Layer G (label group) j)) :
    evaluate G root=some (Nat.card (Cycles G)):=by
  let u:=ends (Fin.last (n+1));let v:=start 0;let D:=delete G u v
  have geometry:Shape D (label group):=by
    refine ⟨threshold G group start ends links,?_⟩
    intro j;rcases blocks j with tiny|big
    · exact Or.inl tiny
    · obtain ⟨P⟩:=big
      exact Or.inr ⟨layer G group start ends atStart atEnd j P⟩
  apply PermissionBridgeCoverage.terminal G root u v connect (label group) geometry
  refine ⟨start (Fin.last (n+1)),?_⟩
  simp [label,v,atStart]

#print axioms same
#print axioms forward
#print axioms terminal
end Paper7.PermissionBridgeBlocks
