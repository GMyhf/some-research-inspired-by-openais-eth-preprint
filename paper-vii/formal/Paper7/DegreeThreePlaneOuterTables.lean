import Paper7.DegreeThreePlaneMeshSource

/-! Closed integer checks for finite exterior panels. All four boundary
inequalities include a transverse endpoint on every incident segment. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer
open Layout

structure Chart {V E:Type} (G:Graph V E) (p:V→Point) (w h:ℕ):Prop where
  injective:Function.Injective p
  distinct:∀i,G.src i≠G.dst i
  clear:∀e v,boxed (p (G.src e)) (p (G.dst e)) (p v)→atEdge G e v
  safe:∀e f,e≠f→simpleGuard G p e f
  boundary:∀v,0≤(p v).1 ∧ (p v).1≤w ∧ 0≤(p v).2 ∧ (p v).2≤h
  transverse:∀e,(0<(p (G.src e)).1 ∨ 0<(p (G.dst e)).1) ∧
    ((p (G.src e)).1<w ∨ (p (G.dst e)).1<w) ∧
    (0<(p (G.src e)).2 ∨ 0<(p (G.dst e)).2) ∧
    ((p (G.src e)).2<h ∨ (p (G.dst e)).2<h)

def Chart.box {V E:Type} {G:Graph V E} {p:V→Point} {w h:ℕ} (c:Chart G p w h):Box w h where
  Id:=E
  mesh:=Layout.lines G p c.injective c.distinct c.clear c.safe
  left_:=⟨by rintro _ ⟨v,rfl⟩;exact (c.boundary v).1, fun e=>(c.transverse e).1⟩
  right_:=⟨by rintro _ ⟨v,rfl⟩;exact (c.boundary v).2.1,fun e=>(c.transverse e).2.1⟩
  bottom:=⟨by rintro _ ⟨v,rfl⟩;exact (c.boundary v).2.2.1,fun e=>(c.transverse e).2.2.1⟩
  top:=⟨by rintro _ ⟨v,rfl⟩;exact (c.boundary v).2.2.2,fun e=>(c.transverse e).2.2.2⟩

namespace Variable
def point:Fin 16→Point:=![(100,400),(100,100),(100,10),(100,0),(160,400),(160,0),(160,100),(160,10),
  (160,20),(160,40),(160,60),(160,80),(180,20),(180,40),(180,60),(180,80)]

def graph (first last:Bool):Graph (Fin 16) (Fin 14) where
  src:=![0,1,2,if first then 1 else 4,6,8,7,8,10,10,12,9,14,11]
  dst:=![1,2,3,6,11,7,if last then 2 else 5,9,9,11,8,13,10,15]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checks:∀a b,Chart (graph a b) point 180 400:=by
  intro a b
  refine ⟨by decide,?_,?_,?_,by decide,?_⟩
  · exact (by decide:∀a b e,(graph a b).src e≠(graph a b).dst e) a b
  · exact (by decide:∀a b e v,boxed (point ((graph a b).src e)) (point ((graph a b).dst e)) (point v)→
      atEdge (graph a b) e v) a b
  · exact (by decide:∀a b e f,e≠f→simpleGuard (graph a b) point e f) a b
  · exact (by decide:∀a b e,
      (0<(point ((graph a b).src e)).1 ∨ 0<(point ((graph a b).dst e)).1) ∧
      ((point ((graph a b).src e)).1<180 ∨ (point ((graph a b).dst e)).1<180) ∧
      (0<(point ((graph a b).src e)).2 ∨ 0<(point ((graph a b).dst e)).2) ∧
      ((point ((graph a b).src e)).2<400 ∨ (point ((graph a b).dst e)).2<400)) a b

def box (first last:Bool):Box 180 400:=(checks first last).box

def node (i:Fin 4):Fin 16:=⟨8+i.val,by omega⟩
def port (i:Fin 4):Fin 16:=⟨12+i.val,by omega⟩
theorem pins:∀i:Fin 4,point (port i)=(180,20+20*(i.val:ℤ)) ∧ point (node i)=(160,20+20*(i.val:ℤ)):=by decide
theorem rails:∀a b (i:Fin 4),let e:Fin 14:=⟨10+i.val,by omega⟩
    ((graph a b).src e,(graph a b).dst e)=if i.val%2=0 then (port i,node i) else (node i,port i):=by decide
end Variable
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Variable.box
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Variable.rails
