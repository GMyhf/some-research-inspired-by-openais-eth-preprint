import Paper7.OrdinaryMenuArtificialWords

/-! The layout fixes its common marker values before the old numerical
tables or their coefficient ring are chosen. Count the obstructed sites
once on the source geometry, then transport their physical names. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativeNetwork NativePackets NativeShadow NativeMesh SelectedPacket ModeLabels AllNodes
open OrdinaryMenuCells.Schedule OrdinaryMenuPublic.Boundary
open scoped Classical
variable {R C S:Type} [CommRing R] [CommRing C] [CommRing S] {N:Net R} {n:ℕ} {bits:Fin n→Bool}

namespace Families
variable (G:Frozen S (host N bits)) (l:(host N bits).V→SourceSeats.Word G.a 64)
  (c:(host N bits).W→SourceSeats.Word G.a 64)
theorem forced_sites (large:cutoff 0≤M N n) (amount:n=32*64*Fintype.card N.E) (clock:G.a=dimension (M N n))
    (cert:OrdinaryMenuCells.full (key l c) (degree (M N n)))
    (rows:∀t v,(G.views t).rg v=l v ⟨_,t.property.2.trans_le G.hu_le⟩) (t:G.Point) (g:Fin 64):
    M N n/(16*64)≤((atPoint G t g).bads (chosen G)).card:=by
  let j:Fin (number_ G):=(index G).symm (t,g)
  have here:query G j=atPoint G t g:=by unfold query;rw [show (index G) j=(t,g) from (index G).apply_symm_apply _]
  have groups:∀j v,(query G j).O.rg v=l v (query G j).d:=fun j v=>rows ((index G) j).1 v
  have room:=at_size large
  have small:32*degree (M N n)*(Fintype.card (SourceSeats.Cell G.a 64))^2≤M N n:=by simpa only [clock] using room.1
  have slots:1024*((2*2^G.a)*64)*64^2≤M N n:=by simpa only [clock] using room.2.1
  have enough:1024*(number_ G)*64^2≤M N n:=(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (count G))).trans slots
  have cnt:Fintype.card (host N bits).E=M N n:=by change Fintype.card (N.E⊕Fin n)=_;simp [M]
  have bound:=all_forced (query G) _ (by decide) cnt (half_rows _ l c _ cert small groups amount) enough j
  change M N n≤16*64*((query G j).bads (chosen G)).card at bound
  rw [here] at bound
  exact (Nat.div_le_div_right bound).trans_eq (Nat.mul_div_cancel_left _ (by decide))
end Families

namespace Artificial.Tables
variable (T:Tables N C) (G:Frozen S (host N bits)) (x:Tape n) (k:ℕ)
theorem forced_return (t:G.Point) (g:Fin 64) (enough:k≤((atPoint G t g).bads x).card)
    {m:ℕ} (β:SelectedRows.Address (G.symbols t) (G.depth t) m) (z:C) (φ:TruncatedProbeMenu.Base→+*C):
    (2:C)^k∣contraction (SelectedRecurrence.childNet (G.symbols t) (G.depth_lt t) t.val z
      (T.pack (literal x) G.F) (T.owners (literal x) G.F (G.views t)) β g):=by
  let H:=T.root bits G
  let q:=atPoint H t g
  have same:q.bads x=(atPoint G t g).bads x:=rfl
  exact q.returned x k (same.symm ▸ enough) (G.symbols t) (G.printed t) β z φ
variable {A L:Type} [CommRing A] [CommRing L] [Algebra ℚ L] [Algebra TruncatedProbeMenu.Base A] {I:Type} [Fintype I]
  (D:NativeShadow.Order S A L) (basis:Module.Basis I TruncatedProbeMenu.Base A) (U:Tables N A)
def map (ρ:A→+*C):Tables N C where
  row v w:=ρ (U.row v w)
  col v w:=ρ (U.col v w)
  left v w y h:=congrArg ρ (U.left v w y h)
  right v w y h:=congrArg ρ (U.right v w y h)
theorem posted (enough:∀t g,k≤((atPoint G t g).bads x).card):
    CanonicalWords D basis (U.root (literal x) G) k:=by
  let H:=U.root (literal x) G
  intro p t j β g
  let ρ:=NativeWords.reduce A (G.index p t+1)
  have read:=actual_word D basis H p t j β g
  apply (congrArg (fun y:NativeWords.Word A (G.index p t+1)=>(2:NativeWords.Word A (G.index p t+1))^k∣y) read).mpr
  exact forced_return (U.map ρ) G x k t g (enough t g) (fromPick (G.symbols t) β.val)
    (ρ (D.coeff (G.probes t j))) (ρ.comp (D.coeff.comp D.base))
end Artificial.Tables
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.Families.forced_sites
#print axioms Paper7.OrdinaryMenuMarkers.Artificial.Tables.forced_return
#print axioms Paper7.OrdinaryMenuMarkers.Artificial.Tables.posted
