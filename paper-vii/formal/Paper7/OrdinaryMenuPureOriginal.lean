import Paper7.OrdinaryMenuPureBoundary
import Paper7.OrdinaryMenuCellMass
/-! One marker vector, fixed to one before the choice of geometry, works
at every certified packing of a quadratically padded original hard core. -/
noncomputable section
namespace Paper7.OrdinaryMenuPure
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels OrdinaryMenuMarkers
open SelectedRows
open scoped Classical BigOperators
variable {R:Type} [CommRing R] {n a B d r:ℕ} {N:Net R}
variable (F:Packing (host N (ones n)) a B) (O:Ownership F d r) (s:Symbols B r) (lab:Printed O.tiles s)
variable (l:(host N (ones n)).V→SourceSeats.Word a r) (c:(host N (ones n)).W→SourceSeats.Word a r)
def key (e:(host N (ones n)).E):SourceSeats.Cell a r:=(l ((host N _).left e),c ((host N _).right e))
variable (idx:Fin a) (rl:∀v,O.rg v=l v idx) (cl:∀v,O.cg v=c v idx)
abbrev mass:ℕ:=Fintype.card N.E+n
include lab rl cl in
theorem full_return (g:Fin r) (delta:ℕ) (cert:OrdinaryMenuCells.full (key l c) delta)
    (small:32*delta*(Fintype.card (SourceSeats.Cell a r))^2≤mass (N:=N) (n:=n))
    (old:4*(r*r)*(2^a)*Fintype.card N.E≤mass (N:=N) (n:=n))
    (t:FinitePrecision.Word (a+1)) (on:Active d t) (fit:d<a) (z:R) (φ:TruncatedProbeMenu.Base→+*R) {j:ℕ} (β:Address s d j):
    (2:R)^((mass (N:=N) (n:=n))/(2*(r*r)*2^a))∣contraction (SelectedRecurrence.childNet s fit t z F O β g):=by
  let M:=mass (N:=N) (n:=n)
  let kept:=(Finset.univ.filter (bad N (ones n) F O t g)).card
  have card:Fintype.card (host N (ones n)).E=M:=by change Fintype.card (N.E⊕Fin n)=_;simp only [Fintype.card_sum,Fintype.card_fin];rfl
  have many:3*M≤4*(r*r)*Fintype.card (both F O g):=by
    have raw:= (OrdinaryMenuCells.marginals (key l c) delta cert (small.trans_eq card.symm) idx g).2
    rw [card] at raw
    change 3*M≤4*(r*r)*Fintype.card {e : (host N (ones n)).E // O.rg ((host N (ones n)).left e)=g ∧ O.cg ((host N (ones n)).right e)=g}
    simpa only [key,rl,cl] using raw
  have occupied_:=occupancy F O s lab g
  have removed_:=removed F s g
  have clean_:=distinct F O s lab t g (MarkerGeometry.active_ne_zero _ on)
  have cap:Fintype.card (both F O g)≤(kept+Fintype.card N.E)*2^a:=
    occupied_.trans (Nat.mul_le_mul_right _ (removed_.trans (Nat.add_le_add_right clean_ _)))
  have both_:=many.trans (Nat.mul_le_mul_left (4*(r*r)) cap)
  change 4*(r*r)*2^a*Fintype.card N.E≤M at old
  have squeeze:M≤(2*(r*r)*2^a)*kept:=by nlinarith only [both_,old]
  have pos:0<2*(r*r)*2^a:=by have pr:0<r:=(Nat.zero_le g.val).trans_lt g.isLt;positivity
  exact (pow_dvd_pow (2:R) ((Nat.div_le_div_right squeeze).trans_eq (Nat.mul_div_cancel_left _ pos))).trans
    (returns N (ones n) F O t g s fit z φ lab on β)
end Paper7.OrdinaryMenuPure
#print axioms Paper7.OrdinaryMenuPure.full_return
