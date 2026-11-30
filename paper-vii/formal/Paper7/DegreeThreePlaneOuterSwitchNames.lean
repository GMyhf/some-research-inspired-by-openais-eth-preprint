import Paper7.DegreeThreePlaneOuterCellNames

/-! The original drawing of every switch sees the same upper/lower,
left/right, and rail names as its neighbors. Private vertex numbers
56 through 79 are interior points of that single physical column. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer
variable {n m:ℕ} (T:ExactTable n m)

def swapAt (c:Fin (K T)) (lo:ℕ) (room:lo+2≤3*m) (v:Fin 80):Name T:=
  if h:v.val<16 then
    let u:Fin 16:=⟨v.val,h⟩
    .mid (.pin ⟨c.val+(if swapRight u then 1 else 0),by have:=c.isLt;split <;>omega⟩
      ⟨lo+swapLevel u,by unfold swapLevel;split <;>omega⟩ (swapRail u))
  else .mid (.cell c ⟨v.val-16,by omega⟩)

theorem swap_pos (c:Fin (K T)) (lo:ℕ) (room:lo+2≤3*m) (actual:(Board.source T)[c.val]=.swap lo room) (v:Fin 80):
    position T (swapAt T c lo room v)=move (180+900*(c.val:ℤ),100+400*(lo:ℤ)) (SwapTile.point v):=by
  have rc:row T c=lo:=by unfold row;rw [actual];rfl
  by_cases h:v.val<16
  · let u:Fin 16:=⟨v.val,h⟩
    have pm:SwapTile.point v=(if swapRight u then 900 else 0,400*(swapLevel u:ℤ)+20+20*((swapRail u).val:ℤ)):=swap_ports u
    rw [pm,swapAt,dif_pos h];apply Prod.ext
    · change 180+900*((c.val+(if swapRight u then 1 else 0):ℕ):ℤ)=180+900*(c.val:ℤ)+(if swapRight u then 900 else 0)
      cases hr:swapRight u <;>simp
      all_goals omega
    · change 100+400*((lo+swapLevel u:ℕ):ℤ)+20+20*((swapRail u).val:ℤ)=100+400*(lo:ℤ)+(400*(swapLevel u:ℤ)+20+20*((swapRail u).val:ℤ))
      push_cast;omega
  · rw [swapAt,dif_neg h];change move (180+900*(c.val:ℤ),100+400*(row T c:ℤ)) (midPt ⟨v.val-16,_⟩)=_
    rw [rc];congr 1;apply congrArg SwapTile.point;apply Fin.ext;change v.val-16+16=v.val;omega

def railAt (c:Fin (K T+1)) (row:Fin (3*m)) (v:Fin 8):Name T:=.mid (.pin (if v.val<4 then c.castSucc else c.succ) row ⟨v.val%4,Nat.mod_lt _ (by decide)⟩)
theorem rail_pos (c:Fin (K T+1)) (r:Fin (3*m)) (v:Fin 8):
    position T (railAt T c r v)=move (180+900*(c.val:ℤ),100+400*(r.val:ℤ)) (Rails.point v):=by
  by_cases h:v.val<4
  · apply Prod.ext <;>simp [position,railAt,midPos,Rails.point,h]
    all_goals omega
  · apply Prod.ext <;>simp [position,railAt,midPos,Rails.point,h]
    all_goals omega

def bottomAt:Fin 4→Name T:=![.left (.join 0 false),.lower false,.lower true,.right (.join 0)]
def topAt:Fin 7→Name T:=![.right (.join (Fin.last m)),.upper 0,.upper 1,.upper 2,.upper 3,.upper 4,.left (.join (Fin.last (3*m)) false)]

theorem bottom_pos (v:Fin 4):position T (bottomAt T v)=Cap.spread (Strip.width T) (Cap.lower v):=by
  have w:900≤Strip.width T:=by unfold Strip.width;omega
  have h:shiftPast (Strip.width T-900) 1130=(Strip.width T:ℤ)+230:=by unfold shiftPast;rw [if_neg (by decide)];omega
  fin_cases v
  · rfl
  · rfl
  · change (230+(Strip.width T:ℤ),20)=(shiftPast (Strip.width T-900) 1130,20)
    rw [h,add_comm]
  · change (230+(Strip.width T:ℤ),100)=(shiftPast (Strip.width T-900) 1130,100)
    rw [h,add_comm]

theorem top_pos (v:Fin 7):position T (topAt T v)=move (0,100+(Strip.height m:ℤ)) (Cap.spread (Strip.width T) (Cap.upper v)):=by
  have w:900≤Strip.width T:=by unfold Strip.width;omega
  have h:shiftPast (Strip.width T-900) 1130=(Strip.width T:ℤ)+230:=by unfold shiftPast;rw [if_neg (by decide)];omega
  have ht:(Strip.height m:ℤ)=1200*(m:ℤ):=by simp [Strip.height];omega
  fin_cases v
  · change (230+(Strip.width T:ℤ),100+1200*(m:ℤ))=(0+shiftPast (Strip.width T-900) 1130,100+(Strip.height m:ℤ)+0)
    rw [h,ht];apply Prod.ext <;>omega
  · change (230+(Strip.width T:ℤ),100+(Strip.height m:ℤ)+80)=(0+shiftPast (Strip.width T-900) 1130,100+(Strip.height m:ℤ)+80)
    rw [h];apply Prod.ext <;>omega
  · rfl
  · rfl
  · rfl
  · rfl
  · change (100,100+400*((3*m:ℕ):ℤ))=(100,100+(Strip.height m:ℤ)+0)
    rw [ht];apply Prod.ext <;>push_cast
    all_goals omega

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.swap_pos
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.top_pos
