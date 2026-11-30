import Paper7.NativeDfsPacketRequestHeader
import Paper7.NativePhysicalEdgeFidelity
/-! For every true physical membership bit, expanding a compact
child word returns the actual child edge value on the correct side. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Packing NativeGraphLabels Scan PortWords

theorem represented (r:Request) (i:Fin (r.E+r.E)) (hi:hits r.x r.y r.d r.g r.p i=true):
    r.state.positions i=fullSpin r.x r.y r.d r.g r.σ i:=by
  let f:=hits r.x r.y r.d r.g r.p
  let z:=fullSpin r.x r.y r.d r.g r.σ
  change (if h:f i=true then z (physical f (ordinal f i h)) else false)=z i
  rw [dif_pos hi,occupied_ordinal]

theorem row_selected (r:Request) (j:Fin r.E) (pk:(placement (graphTag r.x r.y r.a) j).1=r.p)
    (grp:rowGroup r.x r.y r.d (r.x j)=r.g):
    r.Y j=r.σ (Fin.castAdd (amount (colGroup r.x r.y r.d∘r.y) r.g) (number (rowGroup r.x r.y r.d∘r.x) r.g ⟨j,grp⟩)):=by
  have live:present false r.x r.y r.d r.g r.p j=true:=decide_eq_true ⟨pk,grp⟩
  have all:hits r.x r.y r.d r.g r.p (Fin.castAdd r.E j)=true:=(Fin.append_left ..).trans live
  have got:=represented r (Fin.castAdd r.E j) all
  change r.Y j=Fin.append (leftSpin r.x r.y r.d r.g r.σ) (rightSpin r.x r.y r.d r.g r.σ) (Fin.castAdd r.E j) at got
  rw [Fin.append_left] at got
  exact got.trans (dif_pos grp)

theorem col_selected (r:Request) (j:Fin r.E) (pk:(placement (graphTag r.x r.y r.a) j).1=r.p)
    (grp:colGroup r.x r.y r.d (r.y j)=r.g):
    r.X j=r.σ (Fin.natAdd (amount (rowGroup r.x r.y r.d∘r.x) r.g) (number (colGroup r.x r.y r.d∘r.y) r.g ⟨j,grp⟩)):=by
  have live:present true r.x r.y r.d r.g r.p j=true:=decide_eq_true ⟨pk,grp⟩
  have all:hits r.x r.y r.d r.g r.p (Fin.natAdd r.E j)=true:=(Fin.append_right ..).trans live
  have got:=represented r (Fin.natAdd r.E j) all
  change r.X j=Fin.append (leftSpin r.x r.y r.d r.g r.σ) (rightSpin r.x r.y r.d r.g r.σ) (Fin.natAdd r.E j) at got
  rw [Fin.append_right] at got
  exact got.trans (dif_pos grp)
end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.row_selected
#print axioms Paper7.NativeDfsNetwork.PacketPorts.col_selected
