import Paper7.DegreeThreePlaneFaces
import Paper7.DegreeThreePlaneContacts

/-! Exact coordinates of both exterior slots of each cut and of every
allocated vertex of the fourteen-edge ladders in the full strip. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame
open OuterSkeleton Numeric Numeric.ArcBank PlaneCross Contact
variable {n m c:ℕ} {T:ExactTable n m} (F:Frame T c)
variable {L:Type} {W:Wired L} (P:Presentation W) (old:W.V→Address T)

theorem d_name (j:Fin c) (r:Fin 4) (b:Fin 2):
    F.name P old (P.code.n+2*(4*j.val+r.val)+b.val)=F.d j r b:=by
  apply ((congrArg (F.name P old) ?_).trans (F.new_name P old (.inr (j,.inl (r,b)))))
  change _=P.code.n+(8*j.val+2*r.val+b.val);omega
theorem even_name (j:Fin c) (r u:Fin 4):
    F.name P old (P.code.n+8*c+8*(4*j.val+r.val+1)+2*u.val)=F.even j r u:=by
  apply ((congrArg (F.name P old) ?_).trans (F.new_name P old (.inr (j,.inr (.inl (r,u))))))
  change _=P.code.n+(8*c+8*(4*j.val+r.val+1)+2*u.val);omega
theorem odd_name (j:Fin c) (r u:Fin 4):
    F.name P old (P.code.n+8*c+8*(4*j.val+r.val)+2*u.val+1)=F.odd j r u:=by
  apply ((congrArg (F.name P old) ?_).trans (F.new_name P old (.inr (j,.inr (.inr (r,u))))))
  change _=P.code.n+(8*c+8*(4*j.val+r.val)+2*u.val+1);omega
theorem left_name (u:Fin 4):F.name P old (P.code.n+8*c+2*u.val)=F.half false u.rev:=by
  apply ((congrArg (F.name P old) ?_).trans (F.new_name P old (.inl (false,u))))
  change _=P.code.n+(8*c+2*u.val);omega
theorem right_name (u:Fin 4):F.name P old (P.code.n+8*c+8*(4*c)+2*u.val+1)=F.half true u.rev:=by
  apply ((congrArg (F.name P old) ?_).trans (F.new_name P old (.inl (true,u))))
  change _=P.code.n+(8*c+8*(4*c)+2*u.val+1);omega

theorem diamond_end (j:Fin c) (r:Fin 4):
    Prod.map (F.name P old) (F.name P old) (diamondArc P.code.n (4*j.val+r.val))=tip (F.d j r):=by
  exact Prod.ext (F.d_name P old j r 0) (F.d_name P old j r 1)
theorem host_end (e:W.E):Prod.map (F.name P old) (F.name P old) (host P e)=(old (W.G.src e),old (W.G.dst e)):=
  Prod.ext (F.old_name P old _) (F.old_name P old _)

def endbit {A:Type} (x:A×A) (b:Fin 2):A:=if b=0 then x.1 else x.2
theorem endbits {A:Type} (x:A×A):tip (endbit x)=x:=by cases x;rfl
def leftTip (z:Fin (c+1)) (a:Address T×Address T) (b:Fin 2):Address T:=if h:z.val=0 then endbit a b else
  F.d ⟨z.val-1,by have:=z.isLt;omega⟩ 3 b
def rightTip (z:Fin (c+1)) (a:Address T×Address T) (b:Fin 2):Address T:=if h:z.val=c then endbit a b else
  F.d ⟨z.val,by have:=z.isLt;omega⟩ 0 b

theorem left_tip (z:Fin (c+1)) (a:W.E):
    Prod.map (F.name P old) (F.name P old) (fromArc P.code.n (host P a) (4*z.val))=
    tip (F.leftTip z (old (W.G.src a),old (W.G.dst a))):=by
  let a':=(old (W.G.src a),old (W.G.dst a))
  by_cases h:z.val=0
  · have q:F.leftTip z a'=endbit a':=by funext w;rw [leftTip,dif_pos h]
    change _=tip (F.leftTip z a')
    rw [q,endbits,fromArc,if_pos (by omega)];exact F.host_end P old a
  · have t:4*z.val≠0:=by omega
    let j:Fin c:=⟨z.val-1,by have:=z.isLt;omega⟩
    have eq:F.leftTip z a'=F.d j 3:=by funext w;rw [leftTip,dif_neg h]
    have ix:4*z.val-1=4*j.val+(3:Fin 4).val:=by change 4*z.val-1=4*(z.val-1)+3;omega
    change _=tip (F.leftTip z a');rw [eq,fromArc,if_neg t,ix,diamond_end]

theorem right_tip (z:Fin (c+1)) (b:W.E):
    Prod.map (F.name P old) (F.name P old) (toArc P.code.n (host P b) (4*c) (4*z.val))=
    tip (F.rightTip z (old (W.G.src b),old (W.G.dst b))):=by
  let b':=(old (W.G.src b),old (W.G.dst b))
  by_cases h:z.val=c
  · have q:F.rightTip z b'=endbit b':=by funext w;rw [rightTip,dif_pos h]
    change _=tip (F.rightTip z b')
    rw [q,endbits,toArc,if_pos (by omega)];exact F.host_end P old b
  · have t:4*z.val≠4*c:=by omega
    let j:Fin c:=⟨z.val,by have:=z.isLt;omega⟩
    have eq:F.rightTip z b'=F.d j 0:=by funext w;rw [rightTip,dif_neg h]
    change _=tip (F.rightTip z b');rw [eq,toArc,if_neg t]
    exact F.diamond_end P old j 0

theorem before_name (z:Fin (c+1)) (u:Fin 4):
    F.name P old (P.code.n+8*c+8*(4*z.val)+2*u.val)=F.before z u.rev:=by
  by_cases h:z.val=0
  · rw [before,dif_pos h,h];simp only [Nat.mul_zero,Nat.add_zero,left_name]
  · let j:Fin c:=⟨z.val-1,by have:=z.isLt;omega⟩
    have ix:4*z.val=4*j.val+(3:Fin 4).val+1:=by change 4*z.val=4*(z.val-1)+3+1;omega
    rw [ix,even_name,before,dif_neg h]
    simp only [Anchor.hub,Bool.false_eq_true,if_false,if_true,Fin.rev_rev];rfl

theorem after_name (z:Fin (c+1)) (u:Fin 4):
    F.name P old (P.code.n+8*c+8*(4*z.val)+2*u.val+1)=F.after_ z u.rev:=by
  by_cases h:z.val=c
  · rw [after_,dif_pos h,h,right_name]
  · let j:Fin c:=⟨z.val,by have:=z.isLt;omega⟩
    have ix:4*z.val=4*j.val+(0:Fin 4).val:=by change 4*z.val=4*z.val+0;omega
    conv_lhs => arg 4;lhs;lhs;rhs;rhs;rw [ix]
    rw [odd_name,after_,dif_neg h]
    simp only [Anchor.hub,Bool.false_eq_true,if_false,Fin.rev_rev];rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame.before_name
