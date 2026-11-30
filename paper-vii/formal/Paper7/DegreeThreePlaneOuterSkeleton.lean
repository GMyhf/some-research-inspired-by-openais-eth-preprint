import Paper7.DegreeThreePlaneOuterOrder
import Paper7.DegreeThreePlaneBoard

/-! A directed incidence skeleton for the physical panels. The only
sites that are suppressed when a named edge is followed are the seam
ports. The 40 old-figure interior vertices are permanent at each swap.
The source indices of both half-ladders are chronological. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton
open PlaneCross Mesh
open scoped Classical

inductive Site (n m q k:ℕ)
  | base (v:Base.Vertex n m)
  | half (right:Bool) (occ:Fin q) (r:Fin 4)
  | inside (col:Fin k) (v:Fin 40)
  | pin (cut:Fin (k+2)) (row:Fin q) (r:Fin 4)
  deriving DecidableEq
namespace Site
variable {n m q k:ℕ}
def temporary:Site n m q k → Prop|.pin ..=>True|_=>False
end Site
variable {n m q k:ℕ}

inductive Walk (step:Site n m q k → Site n m q k → Prop):Site n m q k → Site n m q k → Prop
  | one {a b}:step a b → Walk step a b
  | via {a u b}:step a u → u.temporary → Walk step u b → Walk step a b

theorem Walk.append {step:Site n m q k → Site n m q k → Prop} {a b c} (h:Walk step a b)
    (t:b.temporary) (z:Walk step b c):Walk step a c:=by
  induction h with
  | one e=>exact .via e t z
  | via e q _ ih=>exact .via e q (ih t z)

def swapRight (v:Fin 16):Bool:=decide ((v.val/4)%2=1)
def swapLevel (v:Fin 16):ℕ:=if v.val<4 ∨ 12≤v.val then 1 else 0
def swapRail (v:Fin 16):Fin 4:=⟨v.val%4,Nat.mod_lt _ (by decide)⟩
theorem swap_ports:∀v:Fin 16,SwapTile.point (v.castLE (by decide))=
    (if swapRight v then 900 else 0,400*(swapLevel v:ℤ)+20+20*((swapRail v).val:ℤ)):=by decide

def swapSite (c:Fin k) (lo:ℕ) (room:lo+2≤q) (v:Fin 56):Site n m q k:=
  if h:v.val<16 then
    let u:Fin 16:=⟨v.val,h⟩
    .pin ⟨c.val+(if swapRight u then 1 else 0),by have:=c.isLt;split <;>omega⟩
      ⟨lo+swapLevel u,by unfold swapLevel;split <;>omega⟩ (swapRail u)
  else .inside c ⟨v.val-16,by have:=v.isLt;omega⟩

def dir {α:Type} (r:Fin 4) (left right:α):α×α:=if r.val%2=0 then (right,left) else (left,right)

def halfArc (right:Bool):Fin 3 → Fin 4×Fin 4:=if right then ![(3,2),(1,2),(1,0)] else ![(0,1),(2,1),(2,3)]

variable (T:ExactTable n m)
abbrev K:ℕ:=(Board.source T).length
abbrev Address:=Site n m (3*m) (K T)

def disjointRow (c:Fin (K T+1)) (r:Fin (3*m)):Prop:=
  if h:c.val<K T then match (Board.source T)[c.val]'h with
    | .straight=>True
    | .swap lo _=>r.val<lo ∨ lo+2≤r.val
  else True

def first (i:Fin (3*m)):Prop:=∀j:Fin (3*m),j < i →  owner T j≠owner T i
def last_ (i:Fin (3*m)):Prop:=∀j:Fin (3*m),i < j →  owner T i≠owner T j

inductive Step:Address T → Address T → Prop
  | straight (c:Fin (K T+1)) (row:Fin (3*m)) (r:Fin 4) (free:disjointRow T c row):
    Step (dir r (Site.pin c.castSucc row r) (Site.pin c.succ row r)).1 (dir r (Site.pin c.castSucc row r) (Site.pin c.succ row r)).2
  | switch (c:Fin (K T)) (lo:ℕ) (room:lo+2≤3*m) (placed:(Board.source T)[c.val]=.swap lo room) (e:Fin 68):
    Step (swapSite c lo room (SwapTile.graph.src e)) (swapSite c lo room (SwapTile.graph.dst e))
  | leftRail (i:Fin (3*m)) (r:Fin 4):
    Step (dir r (Site.half false i r) (Site.pin 0 i.rev r)).1 (dir r (Site.half false i r) (Site.pin 0 i.rev r)).2
  | rightRail (i:Fin (3*m)) (r:Fin 4):
    Step (dir r (Site.pin (Fin.last (K T+1)) (dest T i) r) (Site.half true i r)).1 (dir r (Site.pin (Fin.last (K T+1)) (dest T i) r) (Site.half true i r)).2
  | flank (right:Bool) (i:Fin (3*m)) (a:Fin 3):
    Step (.half right i (halfArc right a).1) (.half right i (halfArc right a).2)
  | fixed (e:Base.Edge n m) (keep:∀l,e≠(Base.wired n m).signal l):
    Step (.base ((Base.graph n m).src e)) (.base ((Base.graph n m).dst e))
  | varIn (i:Fin (3*m)) (start_:first T i):Step (.base (Base.variable_ (owner T i) 0)) (.half false i 3)
  | varNext (i j:Fin (3*m)) (adjacent:i.val+1=j.val) (same:owner T i=owner T j):Step (.half false i 0) (.half false j 3)
  | varOut (i:Fin (3*m)) (end_:last_ T i):Step (.half false i 0) (.base (Base.variable_ (owner T i) 1))
  | clauseIn (i:Fin (3*m)):
    Step (.base ((Base.graph n m).src (Base.clauseSignal (occurrence T i).1 (occurrence T i).2))) (.half true i 0)
  | clauseOut (i:Fin (3*m)):
    Step (.half true i 3) (.base ((Base.graph n m).dst (Base.clauseSignal (occurrence T i).1 (occurrence T i).2)))

abbrev Follow:=Walk (Step T)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.swap_ports
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Walk.append
