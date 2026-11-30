import Paper7.NativeDfsPacketSeatMeaning
/-! The compact creation request's physical pins give the full local
bits used by the original attachment and reindexing construction
for arbitrary inherited tensors. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativeNetwork NativePhysicalSlots NativePhysicalSlots.Packing ModeLabels NativeTiles

theorem child_assignment (r:Request) {R:Type} [CommRing R]
    (A:(v:Fin r.V)→({j:Fin r.E//r.x j=v}→Bool)→R)
    (Z:(h:Fin r.H)→({j:Fin r.E//r.y j=h}→Bool)→R):
    let F:=packing r.x r.y A Z r.loc (unique r.tag)
    let front:=fun i=>(port_labels r.tag i r.d).1;let back:=fun i=>(port_labels r.tag i r.d).2
    let O:=ownership r.x r.y A Z r.loc (unique r.tag) r.symbols r.rows_ r.cols_ front back
    let names:=edgeNumber r.x r.y A Z r.loc (unique r.tag) r.symbols r.rows_ r.cols_ front back r.g
    let bits:=bitView F O r.g (r.σ∘names)
    r.actual=(bits.1 r.p,fun u=>bits.2 r.p u.1 u.2):=by
  apply Prod.ext
  · exact funext (row_bit r)
  · funext v;exact col_bit r v.1 v.2
end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.child_assignment
