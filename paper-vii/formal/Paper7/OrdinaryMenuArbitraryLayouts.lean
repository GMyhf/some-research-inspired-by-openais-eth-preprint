import Paper7.OrdinaryMenuMarkerOriginalSchedules

/-! Explicit linear and quadratic padding families fixed solely by the
number of original wires, before any certified geometry is chosen. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers.Scheduled
open NativeNetwork NativePackets NativeCauchy NativeMesh NativeShadow ModeLabels
open OrdinaryMenuCells.Schedule AllNodes OrdinaryMenuPure
variable {R S:Type} [CommRing R] [CommRing S] (N:Net R)

omit [CommRing R] in
-- The topology alone determines both numbers of disjoint unary markers.
def linearMarkers:=32*64*Fintype.card N.E
omit [CommRing R] in
def quadraticMarkers:=(Fintype.card N.E+1)^2
omit [CommRing R] in
theorem linear_mass:M N (linearMarkers N)=(1+32*64)*Fintype.card N.E:=by
  unfold M linearMarkers
  omega
omit [CommRing R] in
theorem quadratic_mass:
    (Fintype.card N.E+1)^2≤M N (quadraticMarkers N) ∧
    M N (quadraticMarkers N)≤2*(Fintype.card N.E+1)^2 ∧
    Fintype.card N.E*Fintype.card N.E≤M N (quadraticMarkers N):=by
  unfold M quadraticMarkers
  constructor
  · omega
  · constructor <;> nlinarith only [Nat.zero_le (Fintype.card N.E),Nat.zero_le ((Fintype.card N.E)^2)]

variable (G:Frozen S (host N (ones (quadraticMarkers N))))
  (l:(host N (ones (quadraticMarkers N))).V→SourceSeats.Word G.a 64)
  (c:(host N (ones (quadraticMarkers N))).W→SourceSeats.Word G.a 64)
theorem fixed_quadratic (large:cutoff 1≤M N (quadraticMarkers N))
    (clock:G.a=dimension (M N (quadraticMarkers N)))
    (cert:OrdinaryMenuCells.full (OrdinaryMenuPure.key (N:=N) (n:=quadraticMarkers N) l c)
      (degree (M N (quadraticMarkers N))))
    (rows:∀t v,(G.views t).rg v=l v ⟨_,t.property.2.trans_le G.hu_le⟩)
    (cols:∀t v,(G.views t).cg v=c v ⟨_,t.property.2.trans_le G.hu_le⟩)
    (t:Points G.a G.u) (g:Fin 64) {k:ℕ} (β:SelectedRows.Address (G.symbols t) (G.depth t) k)
    (z:R) (φ:TruncatedProbeMenu.Base→+*R):
    (2:R)^(M N (quadraticMarkers N)/(2*(64*64)*2^G.a))∣contraction (SelectedRecurrence.childNet (G.symbols t)
      (t.property.2.trans_le G.hu_le) t.val z G.F (G.views t) β g):=
  quadratic G l c 1 large (by simpa only [Nat.one_mul] using (quadratic_mass N).2.2)
    clock cert rows cols t g β z φ
end Paper7.OrdinaryMenuMarkers.Scheduled
#print axioms Paper7.OrdinaryMenuMarkers.Scheduled.linear_mass
#print axioms Paper7.OrdinaryMenuMarkers.Scheduled.quadratic_mass
#print axioms Paper7.OrdinaryMenuMarkers.Scheduled.fixed_quadratic
