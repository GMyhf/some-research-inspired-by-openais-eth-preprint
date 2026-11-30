import Paper7.DegreeThreeRegularConnectors
import Paper7.DegreeThreeRegularDrawing
import Paper7.DegreeThreePlaneAtlasDrawing

noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularPlacement
open Regular OuterSkeleton Atlas Mesh PlaneCross
open scoped Classical
variable {n m:ℕ} {T:ExactTable n m} (P:Located T) (live:T.Live) (hm:0<m)
def extendedWires:Corridor.Wires (Occurrence.crossed T).net.G (Adj T) (temp T) where
  vertex:=P.wires.vertex.trans (embedding T live)
  permanent v h:=P.wires.permanent v ((classified T live _).mp h)
  path e:=(path_route T live hm (P.wires.path e)).some
def board:Drawing (Occurrence.crossed T).net.G:=
  (extendedWires P live hm).usedDrawing (Occurrence.simple T live) (Degree.incoming T) (Degree.outgoing T)
    ⟨position T,injective T⟩ (A:=(Frame.sheet T).mesh)
    (fun v=>visible T live _ (P.wires.permanent v)) (fun _ _ h=>placed T h)
def contacts:RegularRoof.Contacts (board P live hm) (pins P) where
  h:=RegularRoof.level m
  below v:=RegularRoof.ceiling T ((extendedWires P live hm).node v)
  foot j:=by
    change position T (embedding T live (P.wires.vertex (pins P j)))=_
    rw [pin_at];exact RegularRoof.connector T live j
def fan:Drawing (Fan.graph (Occurrence.crossed T).net.G (pins P)):=
  RegularRoof.drawn (contacts P live hm)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularPlacement
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.RegularPlacement.fan
