import Paper7.OrdinaryMenuArtificialPins

/-! The reported coordinates of the two explicit all-layout families.
All comparisons use the exact posted native child word. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers.Families
open NativeNetwork NativePackets NativeShadow NativeMesh SelectedPacket ModeLabels AllNodes Artificial
open OrdinaryMenuCells.Schedule OrdinaryMenuPublic.Boundary
open scoped Classical
set_option maxHeartbeats 550000
variable {A S L:Type} [CommRing A] [CommRing S] [CommRing L] [Algebra ℚ L]
  [Algebra TruncatedProbeMenu.Base A] {I:Type} [Fintype I] (D:NativeShadow.Order S A L)
  (basis:Module.Basis I TruncatedProbeMenu.Base A) {N:Net A}
variable (H:Frozen S (host N (OrdinaryMenuPure.ones (squareCount N))))
  (ll:(host N (OrdinaryMenuPure.ones (squareCount N))).V→SourceSeats.Word H.a 64)
  (cc:(host N (OrdinaryMenuPure.ones (squareCount N))).W→SourceSeats.Word H.a 64)
theorem square_words (large:cutoff 1≤(Fintype.card N.E+1)^2)
    (clock:H.a=dimension (M N (squareCount N)))
    (cert:OrdinaryMenuCells.full (OrdinaryMenuPure.key (N:=N) (n:=squareCount N) ll cc) (degree (M N (squareCount N))))
    (rows:∀t v,(H.views t).rg v=ll v ⟨_,t.property.2.trans_le H.hu_le⟩)
    (cols:∀t v,(H.views t).cg v=cc v ⟨_,t.property.2.trans_le H.hu_le⟩):
    CanonicalWords D basis H (M N (squareCount N)/(2*(64*64)*2^H.a)):=by
  intro p t j β g
  let ρ:=NativeWords.reduce A (H.index p t+1)
  let T:=Tables.reduced (N:=N) ρ
  let F:=T.root (OrdinaryMenuPure.ones (squareCount N)) H
  rw [actual_word D basis H]
  exact square_return F ll cc large clock cert rows cols t g (fromPick (H.symbols t) β.val)
    (ρ (D.coeff (H.probes t j))) (ρ.comp (D.coeff.comp D.base))

variable {bits:Fin (linearCount N)→Bool} (G:Frozen S (host N bits))
  (l:(host N bits).V→SourceSeats.Word G.a 64) (c:(host N bits).W→SourceSeats.Word G.a 64)
  (left:(v:N.V)→({e:N.E//N.left e=v}→Bool)→A) (right:(v:N.W)→({e:N.E//N.right e=v}→Bool)→A)
attribute [local irreducible] CanonicalWords AllNodes.chosen
theorem linear_words (large:cutoff 0≤(32*64+1)*Fintype.card N.E)
    (clock:G.a=dimension (M N (linearCount N)))
    (cert:OrdinaryMenuCells.full (key l c) (degree (M N (linearCount N))))
    (rows:∀t v,(G.views t).rg v=l v ⟨_,t.property.2.trans_le G.hu_le⟩):
    CanonicalWords D basis ((Tables.localRows left right).root (literal (chosen G)) G) (M N (linearCount N)/(16*64)):=
  Tables.posted G (chosen G) _ D basis (Tables.localRows left right)
    (forced_sites G l c (large.trans_eq (linear_mass N).symm) rfl clock cert rows)
end Paper7.OrdinaryMenuMarkers.Families
#print axioms Paper7.OrdinaryMenuMarkers.Families.square_words
#print axioms Paper7.OrdinaryMenuMarkers.Families.linear_words
