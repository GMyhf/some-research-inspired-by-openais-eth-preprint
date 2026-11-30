import Paper7.DegreeThreePlaneFrameRows

/-! Each half of a seam has exactly five non-rung edges. A boundary
half is the original exterior incidence. An interior half consists
entirely of edges of one of the two actual neighboring tiles. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame
open OuterSkeleton Contact PlaneCross
variable {n m c:ℕ} {T:ExactTable n m} (F:Frame T c)
def boundarySide (b:Bool) (ports:Address T×Address T):Contact.Node→Address T:=
  Sum.elim (endbit ports) (fun u=>F.half b u.rev)
def sideName (b:Bool) (z:Fin (c+1)) (a b':Address T×Address T):Contact.Node→Address T:=
  if b then Sum.elim (F.rightTip z b') (fun u=>F.after_ z u.rev)
  else Sum.elim (F.leftTip z a) (fun u=>F.before z u.rev)
theorem slice (z:Fin (c+1)) (a b:Address T×Address T) (right:Bool) (j:Fin 5):
    F.channel z a b (sliceEdge right j)=Prod.map (F.sideName right z a b) (F.sideName right z a b) (side right j):=by
  unfold channel sideName;exact Contact.sides _ _ _ _ _ _
theorem rung_ (z:Fin (c+1)) (a b:Address T×Address T) (r:Fin 4):
    F.channel z a b (rung r)=dir r (F.before z r) (F.after_ z r):=by
  unfold channel;rw [Contact.beam,Fin.rev_rev]
theorem first_side (z:Fin (c+1)) (a b:Address T×Address T) (first:z.val=0):
    F.sideName false z a b=F.boundarySide false a:=by
  funext x;rcases x with u|u
  · change F.leftTip z a u=endbit a u;rw [leftTip,dif_pos first]
  · change F.before z u.rev=F.half false u.rev;rw [before,dif_pos first]
theorem last_side (z:Fin (c+1)) (a b:Address T×Address T) (last:z.val=c):
    F.sideName true z a b=F.boundarySide true b:=by
  funext x;rcases x with u|u
  · change F.rightTip z b u=endbit b u;rw [rightTip,dif_pos last]
  · change F.after_ z u.rev=F.half true u.rev;rw [after_,dif_pos last]
theorem left_site (z:Fin (c+1)) (a b:Address T×Address T) (h:z.val≠0):
    let j:Fin c:=⟨z.val-1,by have:=z.isLt;omega⟩
    F.sideName false z a b=(fun v=>Site.inside (F.columns j) (loc false v)):=by
  funext x;rcases x with u|u
  · change F.leftTip z a u=_;rw [leftTip,dif_neg h];rfl
  · change F.before z u.rev=_;rw [before,dif_neg h];simp only [Anchor.hub,Bool.false_eq_true,if_false,if_true,Fin.rev_rev];rfl
theorem right_site (z:Fin (c+1)) (a b:Address T×Address T) (h:z.val≠c):
    let j:Fin c:=⟨z.val,by have:=z.isLt;omega⟩
    F.sideName true z a b=(fun v=>Site.inside (F.columns j) (loc true v)):=by
  funext x;rcases x with u|u
  · change F.rightTip z b u=_;rw [rightTip,dif_neg h];rfl
  · change F.after_ z u.rev=_;rw [after_,dif_neg h];simp only [Anchor.hub,Bool.false_eq_true,if_false,Fin.rev_rev];rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame.slice
