import Paper7.DegreeThreePlaneOuterTables

/-! A clause occupies three consecutive slices. At the seam the four
rails are the actual ports of the right half of the exclusive-or gate.
The inward path at x=130 and the outside return at x=170 have separate
segments throughout. Selection of the first and last return branches
is made when the three slices are assembled. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause

def point:Fin 22→Point:=![(0,20),(0,40),(0,60),(0,80),(20,20),(20,40),(20,60),(20,80),
  (20,10),(20,100),(50,10),(50,100),(50,0),(50,400),(130,10),(130,100),
  (130,0),(130,400),(170,0),(170,10),(170,100),(170,400)]

def graph:Graph (Fin 22) (Fin 23) where
  src:=![4,1,6,3,7,5,5,10,8,7,9,10,15,12,11,14,17,14,18,19,20,20,15]
  dst:=![0,5,2,7,6,6,4,8,4,9,11,14,11,10,13,16,15,19,19,20,21,15,14]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checks:Chart graph point 200 400:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>decide

def box:Box 200 400:=checks.box

def port (i:Fin 4):Fin 22:=i.castLE (by decide)
def node (i:Fin 4):Fin 22:=⟨4+i.val,by omega⟩
theorem pins:∀i:Fin 4,point (port i)=(0,20+20*(i.val:ℤ)) ∧ point (node i)=(20,20+20*(i.val:ℤ)):=by decide
theorem rails:∀i:Fin 4, let e:Fin 23:=i.castLE (by decide)
    (graph.src e,graph.dst e)=if i.val%2=0 then (node i,port i) else (port i,node i):=by decide
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.box
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.rails
