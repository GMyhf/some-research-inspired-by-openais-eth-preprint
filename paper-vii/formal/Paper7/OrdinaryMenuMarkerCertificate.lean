import Paper7.OrdinaryMenuMarkerQueries
import Paper7.OrdinaryMenuCellMass
/-! Feed the original collision certificate, on the actual old and marker
wire names and full endpoint words, directly to the deterministic bit fixing. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows SourceSeats
open scoped Classical BigOperators
variable {R:Type} [CommRing R] {n a B r m:ℕ} {N:Net R} {bits:Fin n→Bool}
variable {F:Packing (host N bits) a B} (qs:Fin m→Query (r:=r) F)
variable (l:(host N bits).V→SourceSeats.Word a r) (c:(host N bits).W→SourceSeats.Word a r)
def key (e:(host N bits).E):Cell a r:=(l ((host N bits).left e),c ((host N bits).right e))
abbrev M (N:Net R) (n:ℕ):=Fintype.card N.E+n

theorem half_rows (delta:ℕ) (cert:OrdinaryMenuCells.full (key l c) delta)
    (small:32*delta*(Fintype.card (Cell a r))^2≤M N n)
    (layout:∀j v,(qs j).O.rg v=l v (qs j).d)
    (padding:n=32*r*Fintype.card N.E) (j:Fin m):M N n≤(2*r)*(qs j).size:=by
  let q:=qs j
  have card:Fintype.card (host N bits).E=M N n:=by change Fintype.card (N.E⊕Fin n)=_;simp only [Fintype.card_sum,Fintype.card_fin]
  have part:=((OrdinaryMenuCells.marginals (key l c) delta cert (small.trans_eq card.symm) q.d q.g).1)
  have counts:Fintype.card {e:(host N bits).E//(key l c e).1 q.d=q.g}=Fintype.card (Site F q.O q.g):=by
    rw [q.row_count]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun e=>by change l _ q.d=q.g ↔ q.O.rg _=q.g;rw [layout j];rfl))
  rw [counts,card] at part
  have cut:=q.floor_size
  have bound:=Nat.mul_le_mul_left (4*r) cut
  have enough:8*r*Fintype.card N.E≤M N n:=by unfold M;rw [padding];nlinarith
  change M N n≤2*r*q.size
  nlinarith only [part,bound,enough]

theorem simultaneous (delta:ℕ) (cert:OrdinaryMenuCells.full (key l c) delta)
    (small:32*delta*(Fintype.card (Cell a r))^2≤M N n)
    (layout:∀j v,(qs j).O.rg v=l v (qs j).d)
    (padding:n=32*r*Fintype.card N.E) (room:1024*m*r^2≤M N n) (pr:0<r)
    (j:Fin m) (s:Symbols B r) (labels:Printed (qs j).O.tiles s) {k:ℕ} (β:Address s (qs j).d k)
    (z:R) (φ:TruncatedProbeMenu.Base→+*R):
    (2:R)^(M N n/(16*r))∣contraction (SelectedRecurrence.childNet s (qs j).d.isLt (qs j).t z
      (recolor F (literal (agreed qs))) (colors F (qs j).O _) β (qs j).g):=by
  have card:Fintype.card (host N bits).E=M N n:=by change Fintype.card (N.E⊕Fin n)=_;simp only [Fintype.card_sum,Fintype.card_fin]
  have lo:=all_forced qs (M N n) pr card (half_rows qs l c delta cert small layout padding) room j
  apply (qs j).returned (agreed qs) _ _ s labels β z φ
  exact (Nat.div_le_div_right lo).trans_eq (Nat.mul_div_cancel_left _ (by positivity))
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.simultaneous
