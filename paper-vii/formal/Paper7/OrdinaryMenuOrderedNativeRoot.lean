import Paper7.OrdinaryMenuOrderedNativeLocal
import Paper7.OrdinaryMenuOrdinalFrozen
import Paper7.OrdinaryMenuOrderedJoint

/-! The numbered ordinary root at the exact retained D coordinates.
The geometry is fixed before any canonical scalar child is evaluated. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedNativeReadout
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts SourceFormula SourceHost
open NativeNetwork NativeShadow NativeShadow.Frozen NativePublicFamily NativeMesh
open SourceSeats SourceFilling OrdinaryMenuCore.Padded OrderedExtents OrderedJoint
open OrderedNativeLocal SourceUnions HeavyWords TwoPrinted
open scoped Classical BigOperators
attribute [local irreducible] OrderedExtents.Input.F NamedD.oldLabel NamedD.subdivisionLabel
local instance (p : OrderedExtents.Input) : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies p.N)

variable (p : OrderedExtents.Input) {h v : ℕ}
variable {S B : Type} [CommRing S] [CommRing B]
local notation "a₀" => 2*(v+1)
local notation "row" => NamedD.oldLabel p.F (Order.fin p.n) (places p) a₀
local notation "col" => NamedD.subdivisionLabel p.F (Order.fin p.n) (places p) a₀
local notation "tab" => NativeSigns.tables (A:=B) p.F
local notation "own" => sideOwner p.F
def NativeFit (p : OrderedExtents.Input) (h v : ℕ) : Prop :=
  ∀x y,adjust (oldLoad (sideOwner p.F)
    (NamedD.oldLabel p.F (Order.fin p.n) (places p) (2*(v+1)))
    (NamedD.subdivisionLabel p.F (Order.fin p.n) (places p) (2*(v+1))) x y)≤
      SourceSeats.height (2*(v+1)) (OrdinaryMenu.baselineQuarter (2*(v+1)) h)

variable
  (fit : NativeFit p h v)
  (room : v+1≤Observations.mass (2*(v+1)) h)
  (nodes : Points (2*(v+1)) (v+1) →
    Fin (Observations.mass (2*(v+1)) h*(2^(2*(v+1)+1)-1)+1) → S)
  (sep : ∀t,NativeProbes.Separated (nodes t))

def numbered
    (fit : NativeFit p h v)
    (room : v+1≤Observations.mass a₀ h)
    (nodes : Points a₀ (v+1) → Fin (Observations.mass a₀ h*(2^(a₀+1)-1)+1) → S)
    (sep : ∀t,NativeProbes.Separated (nodes t)) :
    Frozen S (OrderedNativeLocal.graph (h:=h) (B:=B) p row col) :=
  NumberedRoot.frozen (a:=2*(v+1)) (h:=h) (u:=v+1) (S:=S)
    own row col tab (places p) (Nat.mul_pos (by decide : 0<2) (Nat.succ_pos v)) fit
    (Nat.succ_pos v) (Nat.le_mul_of_pos_left _ (by decide : 0<2)) room nodes sep

def coordinate (t : Points a₀ (v+1)) : Fin (v+1) := ⟨_,t.property.2⟩

theorem actual_owner (t : Points a₀ (v+1)) (e : Ports p.N) :
    OrderedNativeLocal.owner (h:=h) (S:=S) (B:=B) p row col (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep) t e=
      OrderedD.owner p (places p) v (retainedOrder v) e (coordinate t) := by
  change ((numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep).views t).rg (.inl (.inl (.inr (p.pins e).1)))=_
  exact NumberedRoot.old_row (a:=2*(v+1)) (h:=h) (u:=v+1)
    (A:=MvPolynomial (Position p.F) B) (S:=S) own row col tab (places p)
    (Nat.mul_pos (by decide : 0<2) (Nat.succ_pos v)) fit
    (Nat.succ_pos v) (Nat.le_mul_of_pos_left _ (by decide : 0<2)) room nodes sep
    (.inr (p.pins e).1) t

end Paper7.OrdinaryMenuPublic.OrderedNativeReadout
#print Paper7.OrdinaryMenuPublic.OrderedNativeReadout.numbered
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeReadout.numbered
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeReadout.actual_owner
