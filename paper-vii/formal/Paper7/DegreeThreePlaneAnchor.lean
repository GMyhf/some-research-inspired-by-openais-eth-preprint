import Paper7.DegreeThreePlaneOuterSkeleton
import Paper7.DegreeThreePlaneCellRoles

/-! The eight lanes at a genuine swap have sixteen exactly oriented
terminal arcs. Their inner ends read the stable diamond and ladder
addresses used in the ordinary graph construction. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Anchor
open SwapTile
def hub (old right:Bool) (r:Fin 4):Fin 40:=if old then
    diamond r (if (r.val%2=0)=(right=false) then 1 else 0)
  else if right then evenHalf 3 r.rev else oddHalf 0 r.rev
def terminal (old right:Bool) (r:Fin 4):Fin 16:=
  ⟨(if old then 0 else 8)+(if right then 4 else 0)+r.val,by have:=r.isLt;split_ifs <;>omega⟩
def inner (u:Fin 40):Fin 56:=⟨16+u.val,by have:=u.isLt;omega⟩
def tip (old right:Bool) (r:Fin 4):Fin 56:=(terminal old right r).castLE (by decide)
def edge (old right:Bool) (r:Fin 4):Fin 56×Fin 56:=
  let x:=tip old right r;let y:=inner (hub old right r)
  if right then dir r y x else dir r x y
set_option maxRecDepth 16000 in
private theorem literal:∀o b r,∃e:Fin 68,(SwapTile.graph.src e,SwapTile.graph.dst e)=edge o b r:=by decide
def level (old right:Bool):ℕ:=if old=right then 0 else 1
private theorem numbers:∀o b r,swapRight (terminal o b r)=b ∧ swapLevel (terminal o b r)=level o b ∧ swapRail (terminal o b r)=r:=by decide

variable {n m:ℕ} (T:ExactTable n m) (c:Fin (K T)) (lo:ℕ) (room:lo+2≤3*m)
def pin (old right:Bool) (r:Fin 4):Address T:=.pin
  ⟨c.val+(if right then 1 else 0),by have:=c.isLt;split_ifs <;>omega⟩
  ⟨lo+level old right,by unfold level;split <;>omega⟩ r
theorem at_pin (old right:Bool) (r:Fin 4):swapSite c lo room (tip old right r)=pin T c lo room old right r:=by
  have small:(tip old right r).val<16:=(terminal old right r).isLt
  obtain ⟨side,row,lane⟩:=numbers old right r
  rw [swapSite,dif_pos small]
  change Site.pin ⟨c.val+(if swapRight (terminal old right r) then 1 else 0),_⟩ ⟨lo+swapLevel (terminal old right r),_⟩ (swapRail (terminal old right r))=_
  simp only [side,row,lane];rfl
theorem at_inner (u:Fin 40):swapSite (n:=n) (m:=m) c lo room (inner u)=.inside c u:=by
  unfold swapSite;rw [dif_neg (by change ¬16+u.val<16;omega)]
  congr 1;apply Fin.ext;change 16+u.val-16=u.val;omega

theorem attached (placed:(Mesh.Board.source T)[c.val]=.swap lo room) (old right:Bool) (r:Fin 4):
    let x:=pin T c lo room old right r;let y:=Site.inside c (hub old right r)
    let z:=if right then dir r y x else dir r x y
    Step T z.1 z.2:=by
  obtain ⟨e,h⟩:=literal old right r
  have arc:=Step.switch (T:=T) c lo room placed e
  have a:=congrArg Prod.fst h;have b:=congrArg Prod.snd h
  change SwapTile.graph.src e=(edge old right r).1 at a
  change SwapTile.graph.dst e=(edge old right r).2 at b
  rw [a,b] at arc
  cases right <;>by_cases even:r.val%2=0 <;>simpa only [edge,Bool.false_eq_true,eq_self,if_false,if_true,dir,even,at_pin,at_inner] using arc
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Anchor
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Anchor.attached
