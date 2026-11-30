import Paper7.DegreeThreePlaneOuterFrame

/-! Exact vertex names for the union of the finite panels. Shared
boundary points have one name. Internal grid points retain their own
cell coordinates, including all private bends of the clause and swap. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer PlaneCross
open scoped Classical
variable {n m q k:ℕ}
inductive Left (q:ℕ)
  | cell (i:Fin q) (v:Fin 8)
  | join (cut:Fin (q+1)) (outer:Bool)
  deriving DecidableEq
inductive Mid (q k:ℕ)
  | cell (c:Fin k) (v:Fin 64)
  | pin (cut:Fin (k+2)) (row:Fin q) (r:Fin 4)
  deriving DecidableEq
inductive Right (m:ℕ)
  | cell (c:Fin m) (v:Fin 32)
  | join (cut:Fin (m+1))
  deriving DecidableEq
inductive Atom (q m k:ℕ)
  | left (v:Left q)
  | mid (v:Mid q k)
  | right (v:Right m)
  | lower (r:Bool)
  | upper (i:Fin 5)
  deriving DecidableEq

def leftIndex:Fin 8→Fin 16:=![1,2,6,7,8,9,10,11]
def leftPt (v:Fin 8):Point:=Variable.point (leftIndex v)
def rightIndex (v:Fin 32):Fin 46:=⟨if v.val<24 then v.val else v.val+14,by have:=v.isLt;split <;>omega⟩
def rightPt (v:Fin 32):Point:=Clause.Figure.point (rightIndex v)
def midIndex (v:Fin 64):Fin 80:=⟨v.val+16,by omega⟩
def midPt (v:Fin 64):Point:=SwapTile.point (midIndex v)

theorem left_table:Function.Injective leftPt ∧ ∀v,0<(leftPt v).1 ∧ (leftPt v).1<180 ∧ 0<(leftPt v).2 ∧ (leftPt v).2<400:=by decide
theorem right_table:Function.Injective rightPt ∧ ∀v,0<(rightPt v).1 ∧ (rightPt v).1<200 ∧ 0<(rightPt v).2 ∧ (rightPt v).2<1200:=by decide
set_option maxRecDepth 16000 in
theorem mid_table:Function.Injective midPt ∧ ∀v,0<(midPt v).1 ∧ (midPt v).1<900 ∧ 0<(midPt v).2 ∧ (midPt v).2<800:=by decide

def baseRow {q:ℕ}:Board.Column q→ℕ|.straight=>0|.swap lo _=>lo
private theorem allSwaps {I:Type} {q:ℕ} (rank:I→ℕ) (xs:List I) (room:xs.length≤q) (c:Board.Column q)
    (mem:c∈Board.columns q rank xs room):∃lo,∃h:lo+2≤q,c=.swap lo h:=by
  induction xs with
  | nil=>cases mem
  | cons p ps ih=>
    rcases List.mem_append.mp mem with h|h
    · exact ih _ h
    · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h;exact ⟨_,_,rfl⟩

variable (T:ExactTable n m)
def row (c:Fin (K T)):ℕ:=baseRow ((Board.source T)[c.val])
theorem room (c:Fin (K T)):row T c+2≤3*m:=by
  obtain ⟨lo,h,hit⟩:=allSwaps Occurrence.target (Occurrence.route T) (Occurrence.length_ T).le ((Board.source T)[c.val]) (List.getElem_mem c.isLt)
  unfold row;rw [hit];exact h

def leftPos:Left q→Point
  | .cell i v=>move (0,100+400*(i.rev.val:ℤ)) (leftPt v)
  | .join cut outer=>(if outer then 160 else 100,100+400*(cut.val:ℤ))
def rightPos (w:ℕ):Right m→Point
  | .cell c v=>move (180+(w:ℤ),100+1200*(c.val:ℤ)) (rightPt v)
  | .join cut=>(230+(w:ℤ),100+1200*(cut.val:ℤ))
def midPos:Mid (3*m) (K T)→Point
  | .cell c v=>move (180+900*(c.val:ℤ),100+400*(row T c:ℤ)) (midPt v)
  | .pin cut r s=>(180+900*(cut.val:ℤ),100+400*(r.val:ℤ)+20+20*(s.val:ℤ))

def position:Atom (3*m) m (K T)→Point
  | .left a=>leftPos a
  | .mid a=>midPos T a
  | .right a=>rightPos (Strip.width T) a
  | .lower r=>(if r then 230+(Strip.width T:ℤ) else 100,20)
  | .upper i=>(if i=0 then 230+(Strip.width T:ℤ) else if i=4 then 100 else 450-50*(i.val:ℤ),100+(Strip.height m:ℤ)+80)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.room
