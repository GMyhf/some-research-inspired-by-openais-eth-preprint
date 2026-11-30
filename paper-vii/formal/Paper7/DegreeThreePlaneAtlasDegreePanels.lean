import Paper7.DegreeThreePlaneOuterPrimitives

/-! The six families of genuine directed panels. At each named
interface vertex the edge orientation determines which neighboring
panel can supply its incoming or its outgoing primitive. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree
open Mesh Mesh.Outer
inductive Panel
  | var (row:ℕ)
  | clause (c:ℕ)
  | swap (c:ℕ)
  | rail (c row:ℕ)
  | low
  | high
  deriving DecidableEq

def east (source:Bool) (r:Fin 4):Bool:=if source then decide (r.val%2=1) else decide (r.val%2=0)
variable {n m:ℕ} (T:ExactTable n m)
def column (c r:ℕ):Panel:=if h:c<K T then
    if row T ⟨c,h⟩≤r ∧ r<row T ⟨c,h⟩+2 then .swap c else .rail c r
  else .rail c r

def panelAt (s:Bool):Name T→Panel
  | .left (.cell i _)=>.var i.rev.val
  | .mid (.cell c _)=>.swap c.val
  | .right (.cell c _)=>.clause c.val
  | .left (.join j _)=>if s then (if j.val=0 then .low else .var (j.val-1))
      else (if j.val=3*m then .high else .var j.val)
  | .right (.join j)=>if s then (if j.val=m then .high else .clause j.val)
      else (if j.val=0 then .low else .clause (j.val-1))
  | .mid (.pin c r t)=>if east s t then
        (if c.val=K T+1 then .clause (r.val/3) else column T c.val r.val)
      else (if c.val=0 then .var r.val else column T (c.val-1) r.val)
  | .lower _=>.low
  | .upper _=>.high

def piece (e:Primitive T):Panel:=
  match e with
  | .var i _=>.var i.rev.val | .clause c _=>.clause c.val | .swap c _=>.swap c.val
  | .rail c r _ _=>.rail c.val r.val | .low _=>.low | .high _=>.high

def fromLeft (s:Bool):LTag→Bool
  | .cell _=>true | .cut top _=>top==s | .pin r=>!(east s r)
def fromRight (s:Bool):RTag→Bool
  | .cell _=>true | .cut top=>top==!s | .pin _ r=>east s r

theorem variable_end:∀a b s e,fromLeft s (ltg (pointAt (Variable.graph a b) s e))=true:=by decide
set_option maxRecDepth 16000 in
theorem clause_end:∀s e,fromRight s (rtg (pointAt Clause.Figure.segments s e))=true:=by decide

def crossingEnd (s:Bool) (v:Fin 80):Bool:=if h:v.val<16 then
  let u:Fin 16:=⟨v.val,h⟩
  east s (swapRail u)==!(swapRight u) else true
set_option maxRecDepth 16000 in
theorem crossover_end:∀s e,crossingEnd s (pointAt SwapTile.segments s e)=true:=by decide

theorem rail_end:∀s e,let v:=pointAt Rails.graph s e
    east s ⟨v.val%4,Nat.mod_lt _ (by decide)⟩=decide (v.val<4):=by decide

def localLeft (first last:Bool):LTag→Bool
  | .cell v=>if v=0 then !first else if v=1 then !last else decide (v.val<4)
  | _=>true
def localRight:RTag→Bool|.cell v=>decide (24≤v.val)|_=>true
def localSwap (v:Fin 80):Bool:=decide (v.val<16 ∨ 56≤v.val)

set_option maxRecDepth 16000 in
theorem unique_var:∀a b s e f,localLeft a b (ltg (pointAt (Variable.graph a b) s e))=true→
    pointAt (Variable.graph a b) s e=pointAt (Variable.graph a b) s f→e=f:=by decide
set_option maxRecDepth 16000 in
theorem unique_clause:∀s e f,localRight (rtg (pointAt Clause.Figure.segments s e))=true→
    pointAt Clause.Figure.segments s e=pointAt Clause.Figure.segments s f→e=f:=by decide
set_option maxRecDepth 16000 in
theorem unique_swap:∀s e f,localSwap (pointAt SwapTile.segments s e)=true→
    pointAt SwapTile.segments s e=pointAt SwapTile.segments s f→e=f:=by decide
theorem unique_rail:∀s e f,pointAt Rails.graph s e=pointAt Rails.graph s f→e=f:=by decide
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree.unique_swap
