import Paper7.NativeBarrierModeConstant
import Paper7.NativeBarrierModePins

namespace Paper7.NativeBarrierMode
open FinitePrecision NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows SelectedPacket NativePacketSum Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups) {R:Type} [CommRing R]
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

theorem packet_rows (β:Address s d n) (p:Fin B) (g:Fin groups)
    (U:Fin (L.rows p g)→Bool→R) (x:Cols L p g→Bool)
    (cross:∀i (_v:Target s p g d n) bit,U i bit=1):
    (∑y:Fin (L.rows p g)→Bool,(∏i,U i (y i))*entry L s small t z β p g (y,x))=
      (if β p g=0 then ∏i,NativeBarrier.blend (U i) (localVal L s t z p g i x) else 0)*
        sourcePowers L s β p g ((fun _=>false),x):=by
  calc
    _=(∑y:Fin (L.rows p g)→Bool,(∏i,U i (y i))*MvPolynomial.coeff (β p g)
        (rowPolynomial L s small t z p g (y,x)))*sourcePowers L s β p g ((fun _=>false),x):=by
      rw [sum_mul]
      apply sum_congr rfl
      intro y _
      change _*(_*_)=(_*_)*_
      exact (mul_assoc _ _ _).symm
    _=_:=by rw [constant_coefficient L s small t z p g U x (β p g) cross]

theorem group_rows (β:Address s d n) (g:Fin groups) (U:(p:Fin B)→Fin (L.rows p g)→Bool→R)
    (x:ColBits L g) (cross:∀p i (_v:Target s p g d n) bit,U p i bit=1):
    (∑y:RowBits L g,(∏p,∏i,U p i (y p i))*
      ∏p,entry L s small t z β p g (y p,fun j=>x p j.1 j.2))=
      ∏p,((if β p g=0 then ∏i,NativeBarrier.blend (U p i)
        (localVal L s t z p g i (fun j=>x p j.1 j.2)) else 0)*
          sourcePowers L s β p g ((fun _=>false),fun j=>x p j.1 j.2)):=by
  simp only [←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (p:Fin B) (y:Fin (L.rows p g)→Bool)=>
    (∏i,U p i (y i))*entry L s small t z β p g (y,fun j=>x p j.1 j.2))]
  apply prod_congr rfl
  intro p _
  exact packet_rows L s small t z β p g (U p) _ (cross p)

theorem incoming_zero (β:Address s d n) (g:Fin groups) (U:(p:Fin B)→Fin (L.rows p g)→Bool→R)
    (x:ColBits L g) (cross:∀p i (_v:Target s p g d n) bit,U p i bit=1)
    (p:Fin B) (positive:β p g≠0):
    (∑y:RowBits L g,(∏p,∏i,U p i (y p i))*
      ∏p,entry L s small t z β p g (y p,fun j=>x p j.1 j.2))=0:=by
  rw [group_rows L s small t z β g U x cross]
  apply prod_eq_zero (mem_univ p)
  rw [if_neg positive,zero_mul]

end Paper7.NativeBarrierMode
#print axioms Paper7.NativeBarrierMode.group_rows
#print axioms Paper7.NativeBarrierMode.incoming_zero
