import Paper7.DegreeThreePlaneOuterClauseData
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem guard_:∀e f,e≠f→simpleGuard segments point e f:=by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem clear_:∀e v,boxed (point (segments.src e)) (point (segments.dst e)) (point v)→atEdge segments e v:=by decide
set_option maxRecDepth 16000 in
theorem checks:Chart segments point 200 1200:=by refine ⟨by decide,by decide,clear_,guard_,by decide,by decide⟩

def box:Box 200 1200:=checks.box
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Outer.Clause.Figure.box
