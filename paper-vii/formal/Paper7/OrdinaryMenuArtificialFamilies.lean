import Paper7.OrdinaryMenuMarkerOriginalSchedules

/-! The two original artificial unary families, with the number of added
components computed from the old wires. Their occupied wire counts are
exact. Each quadratic marker is fixed before the certified layout. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers.Families
open NativeNetwork NativePackets NativeShadow NativeMesh ModeLabels AllNodes
open OrdinaryMenuCells.Schedule
open scoped Classical
variable {R S:Type} [CommRing R] [CommRing S] (N:Net R)
abbrev linearCount:=32*64*Fintype.card N.E
abbrev squareCount:=(Fintype.card N.E)^2+Fintype.card N.E+1
omit [CommRing R] in
theorem linear_mass:M N (linearCount N)=(32*64+1)*Fintype.card N.E:=by
  change Fintype.card N.E+32*64*Fintype.card N.E=(32*64+1)*Fintype.card N.E
  ring
omit [CommRing R] in
theorem square_mass:M N (squareCount N)=(Fintype.card N.E+1)^2:=by
  change Fintype.card N.E+((Fintype.card N.E)^2+Fintype.card N.E+1)=(Fintype.card N.E+1)^2
  ring
theorem square_root:contraction (host N (OrdinaryMenuPure.ones (squareCount N)))=contraction N:=original N _
variable {N} {bits:Fin (linearCount N)→Bool}
variable (G:Frozen S (host N bits))
  (l:(host N bits).V→SourceSeats.Word G.a 64) (c:(host N bits).W→SourceSeats.Word G.a 64)
theorem linear_return (large:cutoff 0≤(32*64+1)*Fintype.card N.E)
    (clock:G.a=dimension (M N (linearCount N)))
    (cert:OrdinaryMenuCells.full (key l c) (degree (M N (linearCount N))))
    (rows:∀t v,(G.views t).rg v=l v ⟨_,t.property.2.trans_le G.hu_le⟩)
    (left:(v:N.V)→({e:N.E//N.left e=v}→Bool)→R)
    (right:(v:N.W)→({e:N.E//N.right e=v}→Bool)→R)
    (t:G.Point) (g:Fin 64) {k:ℕ} (β:SelectedRows.Address (G.symbols t) (G.depth t) k)
    (z:R) (φ:TruncatedProbeMenu.Base→+*R):
    (2:R)^(M N (linearCount N)/(16*64))∣contraction (SelectedRecurrence.childNet (G.symbols t)
      (G.depth_lt t) t.val z (recolor (tablePack left right G.F) (literal (chosen G)))
      (colors _ (tableColors left right G.F (G.views t)) _) β g):=
  Scheduled.linear G l c left right (large.trans_eq (linear_mass N).symm) rfl clock cert rows t g β z φ

variable (H:Frozen S (host N (OrdinaryMenuPure.ones (squareCount N))))
  (ll:(host N (OrdinaryMenuPure.ones (squareCount N))).V→SourceSeats.Word H.a 64)
  (cc:(host N (OrdinaryMenuPure.ones (squareCount N))).W→SourceSeats.Word H.a 64)
theorem square_return (large:cutoff 1≤(Fintype.card N.E+1)^2)
    (clock:H.a=dimension (M N (squareCount N)))
    (cert:OrdinaryMenuCells.full (OrdinaryMenuPure.key (N:=N) (n:=squareCount N) ll cc) (degree (M N (squareCount N))))
    (rows:∀t v,(H.views t).rg v=ll v ⟨_,t.property.2.trans_le H.hu_le⟩)
    (cols:∀t v,(H.views t).cg v=cc v ⟨_,t.property.2.trans_le H.hu_le⟩)
    (t:H.Point) (g:Fin 64) {k:ℕ} (β:SelectedRows.Address (H.symbols t) (H.depth t) k)
    (z:R) (φ:TruncatedProbeMenu.Base→+*R):
    (2:R)^(M N (squareCount N)/(2*(64*64)*2^H.a))∣contraction (SelectedRecurrence.childNet
      (H.symbols t) (H.depth_lt t) t.val z H.F (H.views t) β g):=by
  have size_:Fintype.card N.E*Fintype.card N.E≤1*M N (squareCount N):=by
    rw [one_mul,square_mass,pow_two]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  exact Scheduled.quadratic H ll cc 1 (large.trans_eq (square_mass N).symm) size_ clock cert rows cols t g β z φ
end Paper7.OrdinaryMenuMarkers.Families
#print axioms Paper7.OrdinaryMenuMarkers.Families.linear_mass
#print axioms Paper7.OrdinaryMenuMarkers.Families.square_mass
#print axioms Paper7.OrdinaryMenuMarkers.Families.linear_return
#print axioms Paper7.OrdinaryMenuMarkers.Families.square_return
