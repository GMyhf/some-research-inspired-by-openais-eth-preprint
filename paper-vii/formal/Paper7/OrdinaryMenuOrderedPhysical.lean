import Paper7.OrdinaryMenuOrderedNativeLocal
import Paper7.OrdinaryMenuPaddedLiteralReads
import Paper7.OrdinaryMenuOrdinalCoefficients

/-! A per-port, per-factor identification of the chronological ordinary
file and the evaluated polynomial graph used for native readouts. This
identification is stronger than equality of their model counts. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedPhysical
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula SourceHost
open NativeNetwork NativeRename NativePackets SourceSeats
open OrdinaryMenuCore.Padded OrderedExtents OrderedCount OrderedLocal
open scoped Classical
attribute [local irreducible] OrderedExtents.Input.F

variable (p : OrderedExtents.Input) {a h k : ℕ} {B : Type} [CommRing B]
  (l : Nodes p.F → Word a 64) (c : Position p.F → Word a 64)
  (name : Fin k≃Additional (h:=h) p.F l c)
local notation "fixed" => OrdinaryMenuCore.Padded.fixed p.F l c name

abbrev original (x : CopyCuts.Port p.N p.k → Bool) : Net B :=
  NativeNetwork.revalue (OrderedNativeLocal.input p x)
    (OrderedNativeLocal.graph (h:=h) p l c)

abbrev literal (x : CopyCuts.Port p.N p.k → Bool) : Net B :=
  LiteralPorts.literal (h:=h) (R:=B) p.F (core p x) l c name

def physical (x : CopyCuts.Port p.N p.k → Bool) :
    Iso (original (h:=h) (B:=B) p l c x) (literal (h:=h) (B:=B) p l c name x) where
  edges:=(LiteralPorts.actual (h:=h) (R:=B) p.F (core p x) l c name
    (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x))).edges
  rows:=(LiteralPorts.actual (h:=h) (R:=B) p.F (core p x) l c name
    (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x))).rows
  cols:=(LiteralPorts.actual (h:=h) (R:=B) p.F (core p x) l c name
    (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x))).cols
  left:=(LiteralPorts.actual (h:=h) (R:=B) p.F (core p x) l c name
    (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x))).left
  right:=(LiteralPorts.actual (h:=h) (R:=B) p.F (core p x) l c name
    (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x))).right
  rowEval v z:=
    ((LiteralPorts.actual (h:=h) (R:=B) p.F (core p x) l c name
      (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x))).rowEval v z).trans
      (Observations.lift_row (h:=h) (sideOwner p.F) l c
        (NativeSigns.tables p.F) (OrderedNativeLocal.input p x) v _)
  colEval v z:=
    ((LiteralPorts.actual (h:=h) (R:=B) p.F (core p x) l c name
      (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x))).colEval v z).trans
      (Observations.lift_col (h:=h) (sideOwner p.F) l c
        (NativeSigns.tables p.F) (OrderedNativeLocal.input p x) v _)

theorem old_wire (x : CopyCuts.Port p.N p.k → Bool) (q : Position p.F) (bit : Bool) :
    (physical (h:=h) (B:=B) p l c name x).edges (.inl (.inl (q,bit)))=
      (occurrence p.F fixed q,bit) :=
  LiteralPorts.actual_old_wire (R:=B) p.F (core p x) l c name
    (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x)) q bit

theorem old_clause (x : CopyCuts.Port p.N p.k → Bool) (f : Fin p.F.length) :
    (physical (h:=h) (B:=B) p l c name x).rows (.inl (.inl (.inr f)))=
      .inr (clause p.F fixed f) :=
  LiteralPorts.actual_old_clause (R:=B) p.F (core p x) l c name
    (OrderedSurface.Input.same p (OrderedPopulation.positiveSigns p.d p.k x)) f

theorem selected_returns (x : CopyCuts.Port p.N p.k → Bool) {A K d n : ℕ}
    (F : Packing (original (h:=h) (B:=B) p l c x) A K) (O : Ownership F d 64)
    (s : ModeLabels.Symbols K 64) (small : d<A) (t : FinitePrecision.Word (A+1))
    (z : B) (β : SelectedRows.Address s d n) (g : Fin 64) :
    contraction (SelectedRecurrence.childNet s small t z
      (NativeRename.transport (physical (h:=h) (B:=B) p l c name x) F)
      (NativeRename.owners (physical (h:=h) (B:=B) p l c name x) F O) β g)=
      contraction (SelectedRecurrence.childNet s small t z F O β g) :=
  NativeRename.returns (physical (h:=h) (B:=B) p l c name x) F O s small t z β g

end Paper7.OrdinaryMenuPublic.OrderedPhysical
#print axioms Paper7.OrdinaryMenuPublic.OrderedPhysical.physical
#print axioms Paper7.OrdinaryMenuPublic.OrderedPhysical.old_wire
#print axioms Paper7.OrdinaryMenuPublic.OrderedPhysical.old_clause
#print axioms Paper7.OrdinaryMenuPublic.OrderedPhysical.selected_returns
