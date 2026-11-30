import Paper7.DegreeThreePlaneOuterSkeleton
import Paper7.DegreeThreePlaneOuterTiles

/-! Each active swap cell and each unswitched cell has its named
translated segments in the actual full gallery of chronological columns. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Strip
open Mesh Mesh.Layout
open scoped Classical
variable {n m q:ℕ}

def rails (q:ℕ):Box 900 (400*q):=Box.rows q (fun _=>Rails.box)
def exchange (q lo:ℕ) (room:lo+2≤q):Box 900 (400*q):=
  (((rails lo).stack Swap.box).stack (rails (q-(lo+2)))).reframe rfl (by omega)
def place {q:ℕ}:Board.Column q→Box 900 (400*q)
  | .straight=>rails q
  | .swap lo h=>exchange q lo h

theorem swap_cell {lo:ℕ} (room:lo+2≤q):Includes (exchange q lo room).mesh Swap.box.mesh (0,((400*lo:ℕ):ℤ)):=by
  have upper:=Box.stack_upper (rails lo) Swap.box
  have lower:=Box.stack_lower ((rails lo).stack Swap.box) (rails (q-(lo+2)))
  simpa only [move,zero_add] using lower.comp upper

def free (col:Board.Column q) (row:Fin q):Prop:=match col with
  | .straight=>True
  | .swap lo _=>row.val<lo ∨ lo+2≤row.val

theorem rail_cell (col:Board.Column q) (r:Fin q) (hr:free col r):Includes (place col).mesh Rails.box.mesh (0,((400*r.val:ℕ):ℤ)):=by
  cases col with
  | straight=>exact Box.row q (fun _=>Rails.box) r
  | swap lo room=>
    change r.val<lo ∨ lo+2≤r.val at hr
    have lower:=Box.stack_lower ((rails lo).stack Swap.box) (rails (q-(lo+2)))
    rcases hr with h|h
    · have front:=Box.stack_lower (rails lo) Swap.box
      have cell:=Box.row lo (fun _=>Rails.box) (⟨r.val,h⟩:Fin lo)
      exact (by simpa only [move,zero_add] using lower.comp (front.comp cell))
    · let j:Fin (q-(lo+2)):=⟨r.val-(lo+2),by have:=r.isLt;omega⟩
      have behind:=Box.stack_upper ((rails lo).stack Swap.box) (rails (q-(lo+2)))
      have cell:=Box.row (q-(lo+2)) (fun _=>Rails.box) j
      have eq:(400*lo+800:ℕ)+400*j.val=400*r.val:=by dsimp only [j];omega
      have z:=behind.comp cell
      change Includes (place (.swap lo room)).mesh Rails.box.mesh (0,_) at z
      convert z using 1
      apply congrArg (fun y:ℤ=>(0,y))
      change ((400*r.val:ℕ):ℤ)=((400*lo+800:ℕ):ℤ)+((400*j.val:ℕ):ℤ)
      rw [←Nat.cast_add,eq]

variable (T:ExactTable n m)
def col (c:Fin (K T+1)):Board.Column (3*m):=if h:c.val<K T then (Board.source T)[c.val]'h else .straight
abbrev width:=900*(K T+1)
abbrev height (m:ℕ):=400*(3*m)
def box:Box (width T) (height m):=Box.columns (K T+1) (fun c=>place (col T c))

theorem straight (c:Fin (K T+1)) (r:Fin (3*m)) (hr:disjointRow T c r):Includes (box T).mesh Rails.box.mesh
    (((900*c.val:ℕ):ℤ),((400*r.val:ℕ):ℤ)):=by
  have h:free (col T c) r:=by
    unfold disjointRow at hr
    by_cases e:c.val<K T
    · rw [col,dif_pos e];rw [dif_pos e] at hr
      cases hit:(Board.source T)[c.val] <;>rw [hit] at hr <;>exact hr
    · rw [col,dif_neg e];trivial
  have s:=Box.column (K T+1) (fun c=>place (col T c)) c
  simpa only [move,add_zero,zero_add] using s.comp (rail_cell (col T c) r h)

theorem placed (c:Fin (K T)) (lo:ℕ) (room:lo+2≤3*m) (eq:(Board.source T)[c.val]=.swap lo room):
    Includes (box T).mesh Swap.box.mesh (((900*c.val:ℕ):ℤ),((400*lo:ℕ):ℤ)):=by
  have r:col T c.castSucc=.swap lo room:=by change (if h:c.val<K T then _ else _)=_;rw [dif_pos c.isLt];exact eq
  have s:=Box.column (K T+1) (fun c=>place (col T c)) c.castSucc
  change Includes (box T).mesh (place (col T c.castSucc)).mesh (((900*c.val:ℕ):ℤ),0) at s
  rw [r] at s
  simpa only [move,add_zero,zero_add] using s.comp (swap_cell room)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Strip
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Strip.placed
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Strip.straight
