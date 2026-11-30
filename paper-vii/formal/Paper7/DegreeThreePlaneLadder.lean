import Paper7.DegreeThreePlaneStraight
import Paper7.DegreeThreeXorGraph

/-! The four-terminal figure-7 ladder, physically placed on the integer
grid. All fourteen directed arcs use the actual XOR source and target
tables. The checked geometry excludes intersections of real segments
away from their shared, numbered endpoints. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Ladder
def boundary:Graph (Fin 4) (Fin 2):=⟨![0,2],![1,3]⟩
def grid:Graph (Fin 12) (Fin 14):=⟨fun j=>finSumFinEquiv (XorGraph.source boundary 0 1 j),
  fun j=>finSumFinEquiv (XorGraph.target boundary 0 1 j)⟩
def point:Fin 12→Point:=![(0,-2),(0,8),(8,8),(8,-2),(0,0),(8,0),(0,2),(8,2),(0,4),(8,4),(0,6),(8,6)]

private theorem points:Function.Injective point:=by decide
private theorem distinct:∀e,grid.src e≠grid.dst e:=by decide
private theorem clear:∀(e:Fin 14)(v:Fin 12),boxed (point (grid.src e)) (point (grid.dst e)) (point v)→atEdge grid e v:=by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem segments:∀e f,e≠f→simpleGuard grid point e f:=by decide

def embedded:Drawing grid:=straight grid point points distinct clear segments
theorem planar:Planar grid:=⟨embedded⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Ladder
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Ladder.planar
