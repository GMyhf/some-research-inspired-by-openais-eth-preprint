import Paper7.DegreeThreePlaneFrame
import Paper7.DegreeThreePlaneArcInventory

/-! All locally visible classes of directed edges. The two unclosed
ends on a variable and on each rightward wire tail are retained as
specific numbered edges throughout the global induction. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
open OuterSkeleton Numeric Numeric.Trace Numeric.ArcBank PlaneCross
variable {n m c:ℕ} {T:ExactTable n m}
namespace Frame
variable (F:Frame T c)
def d (j:Fin c) (r:Fin 4) (b:Fin 2):Address T:=.inside (F.columns j) (SwapTile.diamond r b)
def even (j:Fin c) (r u:Fin 4):Address T:=.inside (F.columns j) (SwapTile.evenHalf r u)
def odd (j:Fin c) (r u:Fin 4):Address T:=.inside (F.columns j) (SwapTile.oddHalf r u)
def half (which:Bool) (r:Fin 4):Address T:=.half which F.occ r
def before (z:Fin (c+1)) (r:Fin 4):Address T:=if hz:z.val=0 then F.half false r else
  .inside (F.columns ⟨z.val-1,by have:=z.isLt;omega⟩) (Anchor.hub false true r)
def after_ (z:Fin (c+1)) (r:Fin 4):Address T:=if hz:z.val=c then F.half true r else
  .inside (F.columns ⟨z.val,by have:=z.isLt;omega⟩) (Anchor.hub false false r)
def Placed:Prop:=∀j:Fin c,∃(lo:ℕ) (room:lo+2≤3*m),(Mesh.Board.source T)[(F.columns j).val]=.swap lo room
end Frame
variable {L:Type} {W:Wired L} {ps:List (Wired.Pair L)}
variable (s:Growing.State W ps) (P:Presentation s.net) (p:Wired.Pair L) (xs:List (Fin ps.length))
variable (F:Frame T xs.length) (old:s.net.V→Address T)
def prior (e:s.net.E):Address T×Address T:=(old (s.net.G.src e),old (s.net.G.dst e))
def used (z:Fin xs.length) (r:Fin 4):s.net.E:=s.tracks (xs[z],r)
def oldCut (z:Fin xs.length) (r:Fin 4) (exit_:Bool):Address T×Address T:=
  let host:=prior s old (used s xs z r)
  if exit_ then (F.d z r 1,host.2) else (host.1,F.d z r 0)

inductive Face:ℕ→(Address T×Address T)→Prop
  | kept (e:s.net.E) (na:e≠Phase.a s p) (nb:e≠Phase.b s p) (uncut:∀z r,e≠used s xs z r):
    Face (P.view.e e) (prior s old e)
  | cut (z:Fin xs.length) (r:Fin 4) (exit_:Bool):
    Face (splitName P.code.m (4*z.val+r.val) exit_) (oldCut s xs F old z r exit_)
  | varIn:Face (ladderName P.code.m (4*xs.length) 0 0) ((prior s old (Phase.a s p)).1,F.half false 3)
  | varOut:Face (ladderName P.code.m (4*xs.length) 0 1) (F.half false 0,(prior s old (Phase.a s p)).2)
  | clauseIn:Face (ladderName P.code.m (4*xs.length) (4*xs.length) 2) ((prior s old (Phase.b s p)).1,F.half true 0)
  | clauseOut:Face (ladderName P.code.m (4*xs.length) (4*xs.length) 3) (F.half true 3,(prior s old (Phase.b s p)).2)
  | wire (z:Fin (xs.length+1)) (r:Fin 4):Face (ladderName P.code.m (4*xs.length) (4*z.val) (rung r))
    (dir r (F.before z r) (F.after_ z r))
  | privateArc (u:ℕ) (v w:Address T) (drawing:Step T v w):Face u (v,w)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Face
