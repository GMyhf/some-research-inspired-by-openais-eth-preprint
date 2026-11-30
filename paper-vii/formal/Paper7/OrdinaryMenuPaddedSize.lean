import Paper7.OrdinaryMenuPaddedFormula
import Paper7.FinitePrecisionOrdinaryMenu
import Paper7.AlgebraPermissionUniversalSchedule

/-! The number of fresh clauses comes from the actual baseline fillers
and actual marked components. Both direct MAIN and recursive D have
the same literal input. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open SourceSeats SourceHost NativeNetwork NativePackets DefinitionalCNF OrdinaryPermissions
open CNFCloning SourceFormula MarkerHost
open scoped Classical BigOperators
variable {X R:Type} [Fintype X] [CommRing R] {a h r k B:ℕ}
variable (F:CNF X) (l:Nodes F→SourceSeats.Word a r) (c:Position F→SourceSeats.Word a r)
variable (T:OrdinaryMenu.Tensors (sideOwner F) R)
abbrev Additional:=Added (sideOwner F) l c (height a (OrdinaryMenu.baselineQuarter a h))⊕Units (MarkedSeats.blocks a r h) a
variable (name:Fin k≃Additional (h:=h) F l c)
def fixed (j:Fin k):Bool:=Sum.elim (fun _=>true) polarity (name j)
theorem literal_wires (P:Packing (OrdinaryMenu.graph (h:=h) (sideOwner F) l c T) a B):
    2*lengthSum (host F (fixed F l c name))=wires P.P:=by
  rw [literal_count]
  have old:Fintype.card (Position F)=lengthSum F:=PhysicalCells.positions F
  have fresh:k=Fintype.card (Additional (h:=h) F l c):=(Fintype.card_fin _).symm.trans (Fintype.card_congr name)
  let A:=Added (sideOwner F) l c (height a (OrdinaryMenu.baselineQuarter a h))
  let U:=Units (MarkedSeats.blocks a r h) a
  change k=Fintype.card (A⊕U) at fresh
  have eq_:Fintype.card (Row P.P)=Fintype.card (((Position F×Bool)⊕(A×Bool))⊕(U×Bool)):=Fintype.card_congr P.rowWire
  have rows_:Fintype.card (Row P.P)=wires P.P:=by simp only [Row,wires,Fintype.card_sigma,Fintype.card_fin]
  rw [rows_] at eq_
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,old] at fresh eq_
  omega
theorem linear_size (s h:ℕ):PermissionUniversalSchedule.mass (PermissionUniversalSchedule.depth s h)≤
    96*(s+2*h+2):=by
  let level_:=PermissionUniversalSchedule.depth s h
  have bounds:=PermissionUniversalSchedule.sizes s h
  have hi:2^level_<128*(s+2*h+2):=bounds.2.2
  have level:2≤level_:=by
    by_contra! e
    have q:=Nat.pow_le_pow_right (show 0<2 by decide) (show level_≤1 by omega)
    have lo:64*(s+2*h+2)≤2^level_:=bounds.2.1;omega
  have eq_:2^level_=4*2^(level_-2):=by rw [←show (2:ℕ)^2=4 from rfl,←pow_add];congr 1;omega
  change 3*2^(level_-2)≤_;omega
end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.literal_wires
#print axioms Paper7.OrdinaryMenuCore.Padded.linear_size
