import Paper7.FourCloneMomentCubePacket
import Paper7.FinitePrecisionSelectedRecurrence

/-! Recombine the actual 64 grouped native child contractions at the
same tuple while leaving every exponent fixed. Double-bit polynomial
regularity is applied only after this exact product and finite sum. -/
noncomputable section
namespace Paper7.FourCloneMoment.Cube
open FinitePrecision NativePackets NativeTiles NativePacketSum NativeNetwork SelectedRows SelectedPacket ModeLabels
open scoped Classical BigOperators
variable {a B d r n:ℕ} {R:Type} [CommRing R] {N:Net R} (F:Packing N a B) (O:Ownership F d r)
  (s:Symbols B r) (small:d<a) (t:Word (a+1)) (z:R) (β:Address s d n)
def packetProduct (v:Y F.P) (w:N.E→Bool):R:=
  ∏p,∏g,entry O.tiles s small t z β p g (packetBits O.tiles g (parts O.tiles v (colEquiv F w) g) p)
theorem outer :
    (∏g,contraction (SelectedRecurrence.childNet s small t z F O β g))=
      ∑w:N.E→Bool,∑v:Y F.P,leftValue F v*(∏j,N.rval j w)*packetProduct F O s small t z β v w:=by
  classical
  simp_rw [SelectedRecurrence.child_value,SelectedPacket.value]
  rw [Fintype.prod_sum]
  let c:((N.E→Bool)×Y F.P)≃((g:Fin r)→Bits O.tiles g):=((colEquiv F).prodCongr (Equiv.refl _)).trans (bitEquiv O.tiles).symm
  rw [←c.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro w _;apply Finset.sum_congr rfl;intro v _
  change (∏g,(retainedRow F O g (splitRows O.tiles v g)*retainedCol F O g (splitCols O.tiles (colEquiv F w) g))*
      ∏p,entry O.tiles s small t z β p g (packetBits O.tiles g (parts O.tiles v (colEquiv F w) g) p))=_
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,←split_old_row,←split_old_col]
  have right:rightValue F (colEquiv F w)=∏j,N.rval j w:=by
    unfold rightValue;change (∏j,N.rval j ((colEquiv F).symm (colEquiv F w)))=_;rw [Equiv.symm_apply_apply]
  rw [right,packetProduct];apply congrArg₂ (·*·) rfl;exact Finset.prod_comm
end Paper7.FourCloneMoment.Cube
#print axioms Paper7.FourCloneMoment.Cube.outer
