import Paper7.NativeBarrierModeRows
import Paper7.NativeBarrierUnary

namespace Paper7.NativeBarrierMode
open FinitePrecision NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows NativePacketSum Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups) {R:Type} [CommRing R]
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

theorem constant_rows (p:Fin B) (g:Fin groups) (U:Fin (L.rows p g)→Bool→R) (x:Cols L p g→Bool)
    (cross:∀i (_v:Target s p g d n) bit,U i bit=1):
    weightedRows (n:=n) L s small t z p g U x=
      MvPolynomial.C (∏i,NativeBarrier.blend (U i) (localVal L s t z p g i x)):=by
  rw [weightedRows,map_prod]
  apply prod_congr rfl
  intro i _
  by_cases present:Nonempty (Target s p g d n)
  · obtain ⟨v⟩:=present
    simp [cross i v false,cross i v true,NativeBarrier.blend]
  · letI:IsEmpty (Target s p g d n):=not_nonempty_iff.mp present
    simp [affine,NativeBarrier.blend,map_add,map_mul,map_sub]

theorem constant_coefficient (p:Fin B) (g:Fin groups) (U:Fin (L.rows p g)→Bool→R)
    (x:Cols L p g→Bool) (β:Target s p g d n→₀ℕ)
    (cross:∀i (_v:Target s p g d n) bit,U i bit=1):
    (∑y:Fin (L.rows p g)→Bool,(∏i,U i (y i))*MvPolynomial.coeff β
      (rowPolynomial L s small t z p g (y,x)))=
      if β=0 then ∏i,NativeBarrier.blend (U i) (localVal L s t z p g i x) else 0:=by
  rw [coefficient_rows,constant_rows L s small t z p g U x cross,MvPolynomial.coeff_C]
  simp only [eq_comm]

end Paper7.NativeBarrierMode
#print axioms Paper7.NativeBarrierMode.constant_coefficient
