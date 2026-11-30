import Paper7.NativeLocalDeformation
import Paper7.AlgebraSeatedWords

/-! A ring homomorphism maps the local polynomial of the same real
packing. All endpoints, wire positions, and nominal chart arguments
are preserved by the construction. -/
noncomputable section
namespace Paper7.NativeLocalDeformation
open NativeNetwork NativePackets NativeCauchy NativeDeformation FinitePrecision Polynomial
open scoped Polynomial BigOperators

variable {R S:Type} [CommRing R] [CommRing S] {a B:ℕ} {N:Net R}
  (F:Packing N a B) (φ:R→+*S)

def mapped:Packing (SourceSeats.mapNet N φ) a B where
  P:=F.P
  M:=F.M
  rowWire:=F.rowWire
  colWire:=F.colWire
  aligns:=F.aligns

theorem mapped_left (y:Y F.P):leftValue (mapped F φ) y=φ (leftValue F y):=by
  change (∏v:N.V,φ (N.lval v (rowBits F y)))=φ (∏v:N.V,N.lval v (rowBits F y))
  exact (map_prod φ _ _).symm

theorem mapped_right (x:Xbits F.P):rightValue (mapped F φ) x=φ (rightValue F x):=by
  change (∏v:N.W,φ (N.rval v (colBits F x)))=φ (∏v:N.W,N.rval v (colBits F x))
  exact (map_prod φ _ _).symm

theorem map_polynomial (κ:TruncatedProbeMenu.Base→+*R) (t:Word (a+1)):
    (polynomial F t).map φ=polynomial (mapped F φ) t:=by
  have odd_:IsUnit (oddDen (origin a):R):=by
    simpa only [map_intCast] using (base_odd _ (denominator_odd_part (origin a))).map κ
  change (mapRingHom φ) (deformation F.P _ _ _)=deformation F.P _ _ _
  rw [deformation_map]
  simp only [Function.comp_def,coe_mapRingHom,Polynomial.map_C,map_local φ _ _ _ odd_,mapped_left,mapped_right]
  rfl

end Paper7.NativeLocalDeformation
#print axioms Paper7.NativeLocalDeformation.map_polynomial
