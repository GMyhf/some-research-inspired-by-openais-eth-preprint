import Paper7.OrdinaryMenuOrdinalObservations

/-! The numbered ordinary mask as a complete source root. Its old
vertex and column owner words can be read at each retained coordinate,
including when the old clause tables are polynomials in all input signs. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.NumberedRoot
open SourceSeats SourceFilling SourceHost NativeNetwork NativePackets NativeMesh NativeShadow ModeLabels
open scoped Classical
variable {a h u : ℕ} {E V A S : Type} [Fintype E] [Fintype V] [CommRing A] [CommRing S]
  (own : E×Bool→V) (l : V→Word a 64) (c : E→Word a 64) (T : OrdinaryMenu.Tensors own A)
  (names : Order E) (ha : 0<a)
  (fit : ∀x y,adjust (oldLoad own l c x y)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
local notation "b₀" => OrdinaryMenu.baselineQuarter a h
local notation "H" => OrdinaryMenu.baseline (h:=h) own l c T
local notation "N" => OrdinaryMenu.graph (h:=h) own l c T
local notation "e" => OrdinaryMenuPublic.base own l c fit names
local notation "q" => OrdinaryMenuPublic.halves (h:=h) ha
abbrev wires_ := MarkedSeats.wire q H e
abbrev left_ := MarkedSeats.leftLabel (h:=h) H (OrdinaryMenuPublic.row own l c (SourceSeats.height a b₀))
abbrev right_ := MarkedSeats.rightLabel (h:=h) H (colWord own l c (SourceSeats.height a b₀))
theorem labels (z : Seat a 64 (2*b₀)) :
    (left_ (h:=h) own l c T ((N).left (wires_ own l c T names ha fit z)),
     right_ (h:=h) own l c T ((N).right (wires_ own l c T names ha fit z)))=cell z :=
  MarkedSeats.wire_cell q H e _ _ (OrdinaryMenuPublic.base_cell own l c fit names) z
variable (hu : 0<u) (ua : u≤a) (room : u≤Observations.mass a h)
  (nodes : Points a u→Fin (Observations.mass a h*(2^(a+1)-1)+1)→S)
  (sep : ∀t,NativeProbes.Separated (nodes t))
def frozen : Frozen S N :=
  SourceSeats.root N (wires_ own l c T names ha fit) (left_ (h:=h) own l c T)
    (right_ (h:=h) own l c T) (labels own l c T names ha fit) ha hu ua room nodes sep
local notation "G" => frozen own l c T names ha fit hu ua room nodes sep
theorem packing : (G).F=OrdinaryMenuPublic.packed own l c T names ha fit := rfl
theorem owner (t : Points a u) : (G).views t =
    OrdinaryMenuPublic.owners own l c T names ha fit ⟨_,t.property.2.trans_le ua⟩ := rfl
theorem old_row (v : V) (t : Points a u) :
    ((G).views t).rg (.inl (.inl v))=l v ⟨_,t.property.2.trans_le ua⟩ := rfl
theorem old_column (v : E) (t : Points a u) :
    ((G).views t).cg (.inl (.inl v))=c v ⟨_,t.property.2.trans_le ua⟩ := rfl
end Paper7.OrdinaryMenuPublic.NumberedRoot
#print axioms Paper7.OrdinaryMenuPublic.NumberedRoot.frozen
#print axioms Paper7.OrdinaryMenuPublic.NumberedRoot.old_row
#print axioms Paper7.OrdinaryMenuPublic.NumberedRoot.old_column
