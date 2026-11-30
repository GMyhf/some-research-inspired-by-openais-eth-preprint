import Paper7.FourCloneMomentSeatCoverage
import Paper7.FourCloneMomentFirstPorts
import Paper7.FourCloneMomentOriginalIncidence
import Paper7.NativeDfsPlacedNetwork

/-! Build an actual sparse Appendix D packing on the original net
using public wire identifiers. Row and column locations agree with
the stable cell seating; both group owners are obtained from their
actual vertex labels. The real edge type is retained by the graph. -/
noncomputable section
namespace Paper7.FourCloneMoment.Packed
open NativePackets NativeTiles NativeNetwork NativeDfsNetwork NativePhysicalSlots NativePhysicalSlots.Packing SourceSeats ModeLabels
open scoped Classical BigOperators
variable {R:Type} [CommRing R] (N:Net R) {a E:ℕ} (id:Fin E≃N.E) (rows:N.V→SourceSeats.Word a 64) (cols:N.W→SourceSeats.Word a 64)
  (marked:Fin E→Bool) (live:0<a)
def tags (e:Fin E):Class a:=(rows (N.left (id e)),cols (N.right (id e)))
abbrev where_:=Seats.place (tags N id rows cols) marked live
def packed:Packing N a (packets (tags N id rows cols)) where
  P:=(fromEdges (where_ N id rows cols marked live)).layout
  M:=⟨fun _=>Equiv.refl _,fun _ _=>rfl⟩
  rowWire:=(seats _ (Seats.place_injective _ _ live)).symm.trans id
  colWire:=(seats _ (Seats.place_injective _ _ live)).symm.trans id
  aligns _ _:=rfl
def chart (i:Fin a):Ownership (packed N id rows cols marked live) i.val 64 where
  tiles:=(fromEdges (where_ N id rows cols marked live)).tile (symbols (labels (tags N id rows cols)) i) i.val
  rg v:=rows v i
  cg v:=cols v i
  row_in:=by
    let loc:=where_ N id rows cols marked live;let tag:=tags N id rows cols
    exact row_group (fun e:Fin E=>e) loc (Seats.place_injective _ _ live) (symbols (labels tag) i) (fun e=>rows (N.left (id e)) i)
      (fun e=>(Seats.symbols_exact tag marked live e i).1)
  col_in:=by
    let loc:=where_ N id rows cols marked live;let tag:=tags N id rows cols
    exact col_group (fun e:Fin E=>e) loc (Seats.place_injective _ _ live) (symbols (labels tag) i) (fun e=>cols (N.right (id e)) i)
      (fun e=>(Seats.symbols_exact tag marked live e i).2)
omit [CommRing R] in
theorem printed (i:Fin a):Printed (chart N id rows cols marked live i).tiles (symbols (labels (tags N id rows cols)) i):=
  Sheet.printed .. 
omit [CommRing R] in
theorem initial (e:N.E):
    Routing.first (packed N id rows cols marked live) e ↔ (where_ N id rows cols marked live (id.symm e)).2.val=0:=by
  let loc:=where_ N id rows cols marked live;let uniq:=Seats.place_injective (tags N id rows cols) marked live
  have eq_:=same_seat loc (id.symm e)
  change ((fromEdges loc).layout.rowSlot ((located loc (id.symm e)).1) ((located loc (id.symm e)).2)).val=0 ↔ _
  exact iff_of_eq (congrArg (fun z:Fin (packets (tags N id rows cols))×Slot a=>z.2.val=0) eq_)
omit [CommRing R] in
theorem final_ (e:N.E):
    Routing.last_ (packed N id rows cols marked live) e ↔ (where_ N id rows cols marked live (id.symm e)).2.val=2^a-1:=by
  let loc:=where_ N id rows cols marked live
  have eq_:=same_seat loc (id.symm e)
  change ((fromEdges loc).layout.rowSlot ((located loc (id.symm e)).1) ((located loc (id.symm e)).2)).val=2^a-1 ↔ _
  exact iff_of_eq (congrArg (fun z:Fin (packets (tags N id rows cols))×Slot a=>z.2.val=2^a-1) eq_)
end Paper7.FourCloneMoment.Packed
#print axioms Paper7.FourCloneMoment.Packed.printed
#print axioms Paper7.FourCloneMoment.Packed.initial
