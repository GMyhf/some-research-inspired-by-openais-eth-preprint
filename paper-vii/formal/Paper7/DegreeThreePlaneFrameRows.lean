import Paper7.DegreeThreePlaneFrameSlots

/-! Reading a complete physical ladder gives either the single real
exchange cell containing it, or the exact seam between two cells
(possibly one or both of the original terminal half-ladders). -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame
open OuterSkeleton Numeric Numeric.ArcBank PlaneCross Contact
variable {n m c:ℕ} {T:ExactTable n m} (F:Frame T c)
variable {L:Type} {W:Wired L} (P:Presentation W) (old:W.V→Address T)
def channel (z:Fin (c+1)) (a b:Address T×Address T) (v:Fin 14):Address T×Address T:=
  wire (combine (fun u=>F.before z u.rev) (fun u=>F.after_ z u.rev)) (tip (F.leftTip z a)) (tip (F.rightTip z b)) v

theorem middle_v (j:Fin c) (r:Fin 3) (v:Fin 8):
    F.name P old (P.code.n+2*(4*c)+8*(4*j.val+r.val+1)+v.val)=
    combine (F.even j r.castSucc) (F.odd j r.succ) v:=by
  unfold combine;by_cases even_:v.val%2=0
  · rw [if_pos even_]
    apply (congrArg (F.name P old) ?_).trans (F.even_name P old j r.castSucc (row v))
    change _=P.code.n+8*c+8*(4*j.val+r.val+1)+2*(v.val/2);omega
  · rw [if_neg even_]
    apply (congrArg (F.name P old) ?_).trans (F.odd_name P old j r.succ (row v))
    change _=P.code.n+8*c+8*(4*j.val+(r.val+1))+2*(v.val/2)+1;omega

theorem seam_v (z:Fin (c+1)) (v:Fin 8):
    F.name P old (P.code.n+2*(4*c)+8*(4*z.val)+v.val)=
    combine (fun u=>F.before z u.rev) (fun u=>F.after_ z u.rev) v:=by
  unfold combine;by_cases even_:v.val%2=0
  · rw [if_pos even_]
    apply (congrArg (F.name P old) ?_).trans (F.before_name P old z (row v))
    change _=P.code.n+8*c+8*(4*z.val)+2*(v.val/2);omega
  · rw [if_neg even_]
    apply (congrArg (F.name P old) ?_).trans (F.after_name P old z (row v))
    change _=P.code.n+8*c+8*(4*z.val)+2*(v.val/2)+1;omega

theorem mapped_middle (a b:W.E) (j:Fin c) (r:Fin 3) (v:Fin 14):
    Prod.map (F.name P old) (F.name P old)
      (ladderArc P.code.n (4*c) (host P a) (host P b) (4*j.val+r.val+1) v)=
      Prod.map (Site.inside (F.columns j)) (Site.inside (F.columns j)) (Contact.middle r v):=by
  rw [ladderArc,Contact.mapped]
  have n0:4*j.val+r.val+1≠0:=by omega
  have ne:4*j.val+r.val+1≠4*c:=by have:=j.isLt;have:=r.isLt;omega
  rw [fromArc,if_neg n0,toArc,if_neg ne,Nat.add_sub_cancel]
  have a':=F.diamond_end P old j r.castSucc
  have b':=F.diamond_end P old j r.succ
  change Prod.map _ _ (diamondArc P.code.n (4*j.val+r.val))=_ at a'
  change Prod.map _ _ (diamondArc P.code.n (4*j.val+(r.val+1)))=_ at b'
  rw [a',Nat.add_assoc (4*j.val) r.val 1,b']
  have vf:=funext (F.middle_v P old j r)
  rw [Nat.add_assoc (4*j.val) r.val 1] at vf
  rw [vf]
  fin_cases v <;>rfl

theorem mapped_seam (a b:W.E) (z:Fin (c+1)) (v:Fin 14):
    Prod.map (F.name P old) (F.name P old) (ladderArc P.code.n (4*c) (host P a) (host P b) (4*z.val) v)=
    F.channel z (old (W.G.src a),old (W.G.dst a)) (old (W.G.src b),old (W.G.dst b)) v:=by
  rw [ladderArc,Contact.mapped,F.left_tip,F.right_tip,funext (F.seam_v P old z)]
  rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame.mapped_middle
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame.mapped_seam
