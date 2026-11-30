import Paper7.NativeDfsActiveDepth
import Paper7.NativeDfsActiveProbe
import Paper7.AlgebraNativeSizes
/-! Build the source padding from the actual deterministic incidence
chooser. Rows and columns embed separately in the same floor(3E/64)
slots, including for an empty group. -/
noncomputable section
namespace Paper7.NativeDfsActive.Placed
open NativeNetwork NativeDfsNetwork NativeDfsNetwork.PacketPorts NativePhysicalSlots NativePhysicalSlots.Packing
open NativeGraphLabels NativePackets NativeMesh ModeLabels NativeDfsSchedule

variable (s:ActiveSite)
variable {R:Type} [CommRing R]
abbrev Left (s:ActiveSite) (R:Type):=(v:Fin s.V)→({e:Fin s.E//s.x e=v}→Bool)→R
abbrev Right (s:ActiveSite) (R:Type):=(v:Fin s.H)→({e:Fin s.E//s.y e=v}→Bool)→R
variable (L:Left s R) (H:Right s R)

def net:=ofTables s.x s.y L H
def pack:Packing (net s L H) s.a (packets s.tag):=
  packing s.x s.y L H (placement s.tag) (unique s.tag)

def syms (d:Fin s.a):=symbols (labels s.tag) d
def owns (d:Fin s.a):Ownership (pack s L H) d.val 64:=
  ownership s.x s.y L H (placement s.tag) (unique s.tag) (syms s d) (Scan.rowGroup s.x s.y d) (Scan.colGroup s.x s.y d)
    (fun e=>(port_labels s.tag e d).1) (fun e=>(port_labels s.tag e d).2)

omit [CommRing R] in
theorem wire_number:wires (pack s L H).P=s.E:=(NativeNetwork.wire_count (pack s L H)).trans (Fintype.card_fin _)
omit [CommRing R] in
theorem printed (d:Fin s.a):ModeLabels.Printed (owns s L H d).tiles (syms s d):=
  Sheet.printed (fromEdges (placement s.tag)) (syms s d) d.val

theorem lane_size (b:Bool) (d:Fin s.a) (g:Fin 64):Fintype.card (lane s.tag b d g)≤3*s.E/64:=by
  have volume:packets s.tag*2^s.a≤3*s.E:=(packed s.x s.y s.scale s.delta s.depth s.pos s.large s.active s.left s.right).2.1
  apply (Nat.le_div_iff_mul_le (by decide:0<64)).mpr
  rw [Nat.mul_comm];exact (group_size s.tag b d g).trans volume

def intoFin {T:Type} [Fintype T] {n:ℕ} (h:Fintype.card T≤n):T↪Fin n where
  toFun t:=Fin.castLE h ((Fintype.equivFin T) t)
  inj' _ _ eq:=(Fintype.equivFin T).injective (Fin.ext (congrArg (fun j:Fin n=>j.val) eq))

def padding (d:Fin s.a):Padding (pack s L H) (owns s L H d) where
  capacity:=3*s.E/64
  row g:=intoFin ((Fintype.card_congr (rowHalf (pack s L H) (owns s L H d) g)).le.trans (lane_size s false d g))
  col g:=intoFin ((Fintype.card_congr (colHalf (pack s L H) (owns s L H d) g)).le.trans (lane_size s true d g))
  padded:=by change 64*(3*s.E/64)≤3*Fintype.card (Fin s.E);rw [Fintype.card_fin,Nat.mul_comm 64];exact Nat.div_mul_le_self _ _

end Paper7.NativeDfsActive.Placed
#print axioms Paper7.NativeDfsActive.Placed.padding
