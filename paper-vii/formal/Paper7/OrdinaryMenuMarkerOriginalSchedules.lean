import Paper7.OrdinaryMenuMarkerSchedule
import Paper7.OrdinaryMenuMarkerPrinted
import Paper7.OrdinaryMenuPureOriginal

/-! Both all-layout statements with the public root schedule substituted.
The linear layout fixes its tape before any hard tables are supplied.
The quadratic host fixes all marker tensors before choosing a layout. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers.Scheduled
open NativeNetwork NativePackets NativeCauchy NativeMesh NativeShadow ModeLabels
open OrdinaryMenuCells.Schedule AllNodes
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {N : Net R} {bits : Fin n→Bool}

section Linear
variable (G : Frozen S (host N bits))
  (l : (host N bits).V→SourceSeats.Word G.a 64) (c : (host N bits).W→SourceSeats.Word G.a 64)
  (left : (v:N.V)→({e:N.E//N.left e=v}→Bool)→R)
  (right : (v:N.W)→({e:N.E//N.right e=v}→Bool)→R)
theorem linear (large : cutoff 0≤M N n) (padding : n=32*64*Fintype.card N.E)
    (clock : G.a=dimension (M N n)) (cert : OrdinaryMenuCells.full (key l c) (degree (M N n)))
    (rows : ∀t v,(G.views t).rg v=l v ⟨_,t.property.2.trans_le G.hu_le⟩)
    (t : Points G.a G.u) (g : Fin 64) {k : ℕ} (β : SelectedRows.Address (G.symbols t) (G.depth t) k)
    (z : R) (φ : TruncatedProbeMenu.Base→+*R) :
    (2:R)^(M N n/(16*64))∣contraction (SelectedRecurrence.childNet (G.symbols t)
      (t.property.2.trans_le G.hu_le) t.val z (recolor (tablePack left right G.F) (literal (chosen G)))
      (colors _ (tableColors left right G.F (G.views t)) _) β g) := by
  have room := at_size large
  exact all_tables G l c left right _ cert (by simpa only [clock] using room.1)
    rows padding (by simpa only [clock] using room.2.1) t g β z φ
end Linear

section Quadratic
open OrdinaryMenuPure
variable (G : Frozen S (host N (ones n)))
  (l : (host N (ones n)).V→SourceSeats.Word G.a 64) (c : (host N (ones n)).W→SourceSeats.Word G.a 64)
theorem quadratic (C : ℕ) (large : cutoff C≤M N n) (padding : Fintype.card N.E*Fintype.card N.E≤C*M N n)
    (clock : G.a=dimension (M N n)) (cert : OrdinaryMenuCells.full (OrdinaryMenuPure.key (N:=N) (n:=n) l c) (degree (M N n)))
    (rows : ∀t v,(G.views t).rg v=l v ⟨_,t.property.2.trans_le G.hu_le⟩)
    (cols : ∀t v,(G.views t).cg v=c v ⟨_,t.property.2.trans_le G.hu_le⟩)
    (t : Points G.a G.u) (g : Fin 64) {k : ℕ} (β : SelectedRows.Address (G.symbols t) (G.depth t) k)
    (z : R) (φ : TruncatedProbeMenu.Base→+*R) :
    (2:R)^(M N n/(2*(64*64)*2^G.a))∣contraction (SelectedRecurrence.childNet (G.symbols t)
      (t.property.2.trans_le G.hu_le) t.val z G.F (G.views t) β g) := by
  have room := at_size large
  exact full_return G.F (G.views t) (G.symbols t) (G.printed t) l c _ (rows t) (cols t) g
    _ cert (by simpa only [clock] using room.1) (by simpa only [clock] using room.2.2 _ padding)
    t.val (NativeShadow.active t) (t.property.2.trans_le G.hu_le) z φ β
end Quadratic
end Paper7.OrdinaryMenuMarkers.Scheduled
#print axioms Paper7.OrdinaryMenuMarkers.Scheduled.linear
#print axioms Paper7.OrdinaryMenuMarkers.Scheduled.quadratic
