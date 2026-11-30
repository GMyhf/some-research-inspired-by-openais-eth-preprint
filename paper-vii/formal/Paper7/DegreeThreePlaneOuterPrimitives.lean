import Paper7.DegreeThreePlaneOuterSwitchNames
import Paper7.DegreeThreePlaneOuterCoordinates
import Paper7.DegreeThreePlaneOuterSuppression

/-! The elementary directed edges of all panels have literal names and
coordinates in the same drawing. A temporary point will be suppressed
when recovering a single original edge. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m)

def temp:Name T→Prop
  | .left (.cell i v)=>match v.val with|0=>¬first T i|1=>¬last_ T i|2|3=>True|_=>False
  | .left (.join ..)=>True
  | .mid (.cell _ v)=>40≤v.val
  | .mid (.pin ..)=>True
  | .right (.cell _ v)=>24≤v.val
  | .right (.join _)=>True
  | .lower _=>True
  | .upper i=>i=0 ∨ i=4

inductive Primitive (T:ExactTable n m)
  | var (i:Fin (3*m)) (e:Fin 14)
  | clause (c:Fin m) (e:Fin 51)
  | swap (c:Fin (K T)) (e:Fin 92)
  | rail (c:Fin (K T+1)) (row:Fin (3*m)) (ok:disjointRow T c row) (e:Fin 4)
  | low (e:Fin 3)
  | high (e:Fin 6)

def varGraph (i:Fin (3*m)):=Variable.graph (decide (first T i)) (decide (last_ T i))
def pointAt {V E:Type} (G:Graph V E) (s:Bool) (e:E):V:=if s then G.src e else G.dst e
namespace Primitive
variable {T}
def endAt (s:Bool):Primitive T→Name T
  | .var i e=>lvar T i (pointAt (varGraph T i) s e)
  | .clause c e=>rclause T c (pointAt Clause.Figure.segments s e)
  | .swap c e=>swapAt T c (row T c) (room T c) (pointAt SwapTile.segments s e)
  | .rail c r _ e=>railAt T c r (pointAt Rails.graph s e)
  | .low e=>bottomAt T (pointAt (Cap.chain 3) s e)
  | .high e=>topAt T (pointAt (Cap.chain 6) s e)
abbrev src:=endAt (T:=T) true
abbrev dst:=endAt (T:=T) false
end Primitive

def Adj (a b:Name T):Prop:=∃e:Primitive T,e.src=a ∧ e.dst=b
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Primitive.endAt
