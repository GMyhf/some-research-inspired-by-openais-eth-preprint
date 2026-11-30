import Paper7.DegreeThreePlaneOuterClauseGeometry
import Paper7.DegreeThreePlaneOuterClauseNames
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
def trace:Trace graph box.mesh:=by
  refine ⟨bends,point∘node,checks.injective.comp nodes_injective,fun x=>⟨_,rfl⟩,⟨segment,segments_injective⟩,?_⟩
  intro i;left
  exact ⟨congrArg point (ends i).1,congrArg point (ends i).2⟩

def drawing:Drawing graph:=trace.drawing

def base (j:Fin 12):V:=j.castLE (by decide)
def half (t:Fin 3) (r:Fin 4):V:=⟨12+4*t.val+r.val,by omega⟩
def seam (t:Fin 3) (r:Fin 4):V:=⟨24+4*t.val+r.val,by omega⟩
def edge (a b:V):Prop:=∃e,graph.src e=a ∧ graph.dst e=b
instance (a b:V):Decidable (edge a b):=by unfold edge;infer_instance

theorem keptMain:∀i:Fin 12,i≠2→i≠4→i≠5→edge (base i) (base (Base.clauseNext 0 i)):=by decide
theorem keptAlt:∀j:Fin 6,j≠0→edge (base (Base.altSource j)) (base (Base.altTarget j)):=by decide
theorem signal:∀t:Fin 3,
    edge (base (Base.directPosition t)) (half t 0) ∧ edge (half t 3) (base ⟨2*t.val+1,by omega⟩):=by decide
theorem halfLadder:∀t:Fin 3,edge (half t 3) (half t 2) ∧ edge (half t 1) (half t 2) ∧ edge (half t 1) (half t 0):=by decide
theorem pins:∀(t:Fin 3) (r:Fin 4),
    point (node (.inl (seam t r)))=(0,400*(t.val:ℤ)+20+20*(r.val:ℤ)) ∧
    (if r.val%2=0 then edge (half t r) (seam t r) else edge (seam t r) (half t r)):=by decide
theorem sleeves:edge 36 (base 0) ∧ edge (base 5) 37 ∧ point (node (.inl 36))=(50,0) ∧ point (node (.inl 37))=(50,1200):=by decide
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure.drawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure.keptMain
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure.pins
