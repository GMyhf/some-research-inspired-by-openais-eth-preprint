import Paper7.OrdinaryMenuOrderedNativeLocal
import Paper7.OrdinaryMenuOrderedNativeRoot

/-! Actual canonical scalar children at the retained coordinates of the
numbered ordinary root. The local group values are the numerical lifts
of the printed child networks, including the public interpolation weight. -/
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

variable (p : OrderedExtents.Input) {a h v : ℕ}
variable {S B L : Type} [CommRing S] [CommRing B] [Field L] [Algebra ℚ L]
  [Algebra TruncatedProbeMenu.Base B] {I : Type} [Fintype I]
  (D : NativeShadow.Order S B L) (basis : Module.Basis I TruncatedProbeMenu.Base B)
  (l : Nodes p.F → SourceSeats.Word a 64) (c : Position p.F → SourceSeats.Word a 64)
  (G : Frozen S (OrderedNativeLocal.graph (h:=h) (B:=B) p l c))
  (yd : Ports p.N → HeavyWords.Word v (Fin 64))

def scalar (q : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice q t)
    (coord : Fin (v+1))
    (same : ∀e,OrderedNativeLocal.owner p l c G t e=yd e coord) :
    OwnedReadout.Scalar yd L where
  coord:=coord
  scale:=NativePublicFamily.weight D G t j
  group g x:=OrderedNativeLocal.localFactor p l c G D basis q t j β g
    (fun e => x ⟨e.val,(same e.val).symm.trans e.property⟩)

theorem scalar_value (q : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice q t)
    (coord : Fin (v+1))
    (same : ∀e,OrderedNativeLocal.owner p l c G t e=yd e coord)
    (x : Ports p.N → Bool) :
    OwnedReadout.scalarValue yd (scalar p D basis l c G yd q t j β coord same) x=
      NativePublicFamily.weight D G t j *
        ∏g : Fin 64,D.embed (OrderedNativeLocal.factor p l c G D basis q t j β g x) := by
  change NativePublicFamily.weight D G t j *
    (∏g : Fin 64,OrderedNativeLocal.localFactor p l c G D basis q t j β g (fun e => x e.val))=_
  simp only [OrderedNativeLocal.reads_group]

theorem scalar_words (q : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice q t)
    (g : Fin 64) (x : Ports p.N → Bool) :
    NativeWords.reduce B (G.index q t+1)
      (OrderedNativeLocal.factor p l c G D basis q t j β g x)=
    NativeWords.reduce B (G.index q t+1)
      (contraction (NativeShadow.Frozen.child D
        (G.revalue (OrderedNativeLocal.input (B:=B) p x)) q t j β g)) :=
  NativePublicFamily.actual_words D G basis
    (fun x => OrderedNativeLocal.input p x) q t j β g x

section Numbered
local notation "a₀" => 2*(v+1)
local notation "row" => NamedD.oldLabel p.F (Order.fin p.n) (places p) a₀
local notation "col" => NamedD.subdivisionLabel p.F (Order.fin p.n) (places p) a₀
local notation "tab" => NativeSigns.tables (A:=B) p.F
local notation "own" => sideOwner p.F
variable
  (fit : NativeFit p h v)
  (room : v+1≤Observations.mass (2*(v+1)) h)
  (nodes : Points (2*(v+1)) (v+1) →
    Fin (Observations.mass (2*(v+1)) h*(2^(2*(v+1)+1)-1)+1) → S)
  (sep : ∀t,NativeProbes.Separated (nodes t))


def child (q : ℕ) (t : Points a₀ (v+1))
    (j : (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep).Probe)
    (β : (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep).Choice q t) :
    OwnedReadout.Scalar (OrderedD.owner p (places p) v (retainedOrder v)) L :=
  scalar p D basis row col (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep)
    (OrderedD.owner p (places p) v (retainedOrder v)) q t j β (coordinate t)
    (actual_owner (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep t)

theorem child_value (q : ℕ) (t : Points a₀ (v+1))
    (j : (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep).Probe)
    (β : (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep).Choice q t) (x : Ports p.N → Bool) :
    OwnedReadout.scalarValue (OrderedD.owner p (places p) v (retainedOrder v))
      (child p D basis fit room nodes sep q t j β) x=
      NativePublicFamily.weight D (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep) t j *
        ∏g : Fin 64,D.embed (OrderedNativeLocal.factor p row col
          (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep) D basis q t j β g x) :=
  scalar_value p D basis row col (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep)
    (OrderedD.owner p (places p) v (retainedOrder v)) q t j β (coordinate t)
    (actual_owner (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep t) x

theorem whole_terminal (q : ℕ) (x : Ports p.N → Bool) :
    D.embed (OrderedNativeLocal.terminal p row col (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep) D basis q x)=
      ∑t : Points a₀ (v+1),∑j : (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep).Probe,
        ∑β : (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep).Choice q t,
          OwnedReadout.scalarValue (OrderedD.owner p (places p) v (retainedOrder v))
            (child p D basis fit room nodes sep q t j β) x := by
  simp only [child_value]
  simpa only [OrderedNativeLocal.reads_group] using
    OrderedNativeLocal.expanded p row col
      (numbered (h:=h) (v:=v) (S:=S) (B:=B) p fit room nodes sep) D basis q x

end Numbered
end Paper7.OrdinaryMenuPublic.OrderedNativeReadout
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeReadout.scalar_value
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeReadout.scalar_words
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeReadout.actual_owner
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeReadout.child_value
#print axioms Paper7.OrdinaryMenuPublic.OrderedNativeReadout.whole_terminal
