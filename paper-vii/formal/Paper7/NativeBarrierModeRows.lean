import Paper7.FinitePrecisionSelectedPacket

/-! Sum the physical independent unary rows before taking their actual
incoming coefficient. All-ones rows contribute the polynomial one. -/
namespace Paper7.NativeBarrierMode
open FinitePrecision NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows SelectedPacket NativePacketSum Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups) {R:Type} [CommRing R]
  (s:Symbols B groups) (small:d<a) (t:Word (a+1)) (z:R)

noncomputable def weightedRows (p:Fin B) (g:Fin groups) (U:Fin (L.rows p g)→Bool→R)
    (x:Cols L p g→Bool):MvPolynomial (Target s p g d n) R:=
  ∏i,(MvPolynomial.C (U i false)+(MvPolynomial.C (U i true)-MvPolynomial.C (U i false))*
    affine (localVal L s t z p g i x) (targetCoeff L s small t z p g i))

theorem row_sum (p:Fin B) (g:Fin groups) (U:Fin (L.rows p g)→Bool→R) (x:Cols L p g→Bool):
    (∑y:Fin (L.rows p g)→Bool,MvPolynomial.C (∏i,U i (y i))*
      rowPolynomial (n:=n) L s small t z p g (y,x))=weightedRows L s small t z p g U x:=by
  simp only [rowPolynomial,map_prod,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i (bit:Bool)=>MvPolynomial.C (U i bit)*
    literal bit (affine (localVal L s t z p g i x) (targetCoeff L s small t z p g i)))]
  apply prod_congr rfl
  intro i _
  simp only [Fintype.univ_bool,sum_insert,mem_singleton,reduceCtorEq,not_false_eq_true,sum_singleton,literal,ite_true,ite_false]
  ring

theorem coefficient_rows (p:Fin B) (g:Fin groups) (U:Fin (L.rows p g)→Bool→R)
    (x:Cols L p g→Bool) (β:Target s p g d n→₀ℕ):
    (∑y:Fin (L.rows p g)→Bool,(∏i,U i (y i))*MvPolynomial.coeff β
      (rowPolynomial L s small t z p g (y,x)))=
      MvPolynomial.coeff β (weightedRows L s small t z p g U x):=by
  rw [←row_sum]
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul]

theorem ones_polynomial (p:Fin B) (g:Fin groups) (x:Cols L p g→Bool):
    weightedRows (n:=n) L s small t z p g (fun _ _=>1) x=1:=by
  simp [weightedRows]

theorem ones_coefficient (p:Fin B) (g:Fin groups) (x:Cols L p g→Bool) (β:Target s p g d n→₀ℕ):
    (∑y:Fin (L.rows p g)→Bool,MvPolynomial.coeff β (rowPolynomial L s small t z p g (y,x)))=
      if β=0 then 1 else 0:=by
  have h:=coefficient_rows L s small t z p g (fun _ _=>1) x β
  simpa only [prod_const_one,one_mul,ones_polynomial,MvPolynomial.coeff_one,eq_comm] using h

end Paper7.NativeBarrierMode
#print axioms Paper7.NativeBarrierMode.row_sum
#print axioms Paper7.NativeBarrierMode.ones_coefficient
