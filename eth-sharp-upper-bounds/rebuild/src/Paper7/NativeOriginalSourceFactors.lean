import Paper7.FinitePrecisionSelectedPacket
import Paper7.NativeOriginalFilteredMoment

/-! A rectangular serialization of the original address uses zero
for absent target labels. Its source factors are exactly the original
sourcePowers, including crossing tiles with no real columns. -/
namespace Paper7.NativeOriginalSourceFactors
open NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows Finset
open scoped BigOperators

def dense {B groups d n:ℕ} {s:Symbols B groups} (β:Address s d n)
    (p:Fin B) (h:Fin groups) (r:Tile d) (k:Fin n):ℕ:=
  if cross:Crossing s p h r then (β p h) (⟨r,cross⟩,k) else 0

theorem product_eq {R:Type} [CommRing R] {a B d groups n:ℕ} {G:Layout a B}
    (L:TileMap G d groups) (s:Symbols B groups) (β:Address s d n)
    (p:Fin B) (g:Fin groups) (x:PBits L p g):
    (∏h:Fin groups,∏r:Tile d,∏k:Fin n,if src s p r=g then
      (SelectedRows.measurement L (R:=R) p g r k.val x.2)^(dense β p h r k) else 1)=
      SelectedPacket.sourcePowers L s β p g x:=by
  classical
  unfold SelectedPacket.sourcePowers
  apply prod_congr rfl
  intro h _
  let val (r:Tile d):R:=∏k:Fin n,if src s p r=g then
    (SelectedRows.measurement L (R:=R) p g r k.val x.2)^(dense β p h r k) else 1
  have sub:(∏r:{r:Tile d // Crossing s p h r},val r.val)=
      ∏r:Tile d,if Crossing s p h r then val r else 1:=by
    rw [←prod_filter]
    exact (Finset.prod_subtype (p:=Crossing s p h) (univ.filter (Crossing s p h)) (by simp) val).symm
  have full:(∏r:Tile d,val r)=∏r:Tile d,if Crossing s p h r then val r else 1:=by
    apply prod_congr rfl
    intro r _
    by_cases cross:Crossing s p h r
    · rw [if_pos cross]
    · simp only [if_neg cross,val,dense,dif_neg cross,pow_zero,ite_self,prod_const_one]
  change (∏r:Tile d,val r)=_
  rw [full,←sub,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro r _
  apply prod_congr rfl
  intro k _
  simp only [dense,dif_pos r.property]

theorem original_factor {R:Type} [CommRing R] {a B d groups n N:ℕ} {G:Layout a B}
    (L:TileMap G d groups) (s:Symbols B groups) (β:Address s d n)
    (p:Fin B) (g h:Fin groups) (order:Fin N≃Cols L p g)
    (r:Tile d) (k:Fin n) (X:Cols L p g→Bool):
    (if (src s p r).val=g.val then
      (NativeMoment.moment R N k.val (NativeOriginalFilteredMoment.indices L p g order)
        (fun j=>NativeOriginalFilteredMoment.bits L p g order X j &&
          decide (NativeOriginalFilteredMoment.tiles L p g order j=r.val)))^(dense β p h r k) else 1)=
      if src s p r=g then (SelectedRows.measurement L p g r k.val X)^(dense β p h r k) else 1:=by
  rw [NativeOriginalFilteredMoment.measurement]
  simp only [Fin.val_inj]

#print axioms product_eq
#print axioms original_factor
end Paper7.NativeOriginalSourceFactors
