import Paper7.NativeBarrierModeRows

namespace Paper7.NativeBarrierMode
open FinitePrecision NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows SelectedPacket Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups) {R:Type} [CommRing R]
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

def outgoingZero (β:Address s d n) (p:Fin B) (g:Fin groups):Prop:=
  ∀h (v:Target s p h d n),src s p v.1.val=g→(β p h) v=0

theorem measurement_zero (p:Fin B) (g:Fin groups) (r:Tile d) (k:ℕ):
    measurement L (R:=R) p g r k (fun _=>false)=0:=by
  simp [measurement,bitR]

theorem powers_zero (β:Address s d n) (p:Fin B) (g:Fin groups) (y:Fin (L.rows p g)→Bool):
    sourcePowers L s β p g (y,fun _=>false)=if outgoingZero s β p g then (1:R) else 0:=by
  by_cases yes:outgoingZero s β p g
  · rw [if_pos yes,sourcePowers]
    apply prod_eq_one
    intro h _
    apply prod_eq_one
    intro v _
    by_cases hit:src s p v.1.val=g
    · rw [if_pos hit,yes h v hit,pow_zero]
    · rw [if_neg hit]
  · rw [if_neg yes,sourcePowers]
    obtain ⟨h,v,hit,ne⟩:∃ (h:Fin groups) (v:Target s p h d n),src s p v.1.val=g∧(β p h) v≠0:=by
      by_contra! all
      exact yes (fun h v hit=>all h v hit)
    apply prod_eq_zero (mem_univ h)
    apply prod_eq_zero (mem_univ v)
    rw [if_pos hit,measurement_zero,zero_pow ne]

theorem pinned_packet (β:Address s d n) (p:Fin B) (g:Fin groups):
    (∑y:Fin (L.rows p g)→Bool,entry L s small t z β p g (y,fun _=>false))=
      (if β p g=0 then (1:R) else 0)*(if outgoingZero s β p g then 1 else 0):=by
  simp only [entry,powers_zero,←sum_mul]
  rw [ones_coefficient]

end Paper7.NativeBarrierMode
#print axioms Paper7.NativeBarrierMode.pinned_packet
