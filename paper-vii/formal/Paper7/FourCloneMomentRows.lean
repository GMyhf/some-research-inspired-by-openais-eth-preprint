import Paper7.FourCloneMomentPartialShift
import Paper7.AlgebraPermissionUniversalVertex
import Paper7.AlgebraPermissionUniversalMatrix

/-! On the actual original node, sum all real subdivision rows. The
inserted source measurement depends on columns alone, so the same
physical-port vertex transform works for both the singleton and the
zero address. No incidence graph is replaced or contracted in advance. -/
noncomputable section
namespace Paper7.FourCloneMoment.Mode
open FinitePrecision NativePackets NativeTiles NativeNetwork NativePacketSum FiniteTiles ModeLabels SelectedRows SelectedPacket
  PermissionUniversalRouting PermissionUniversalVertex ZeroMode SubdivisionSpin
open scoped BigOperators
variable {a B d r n:ℕ} {R:Type} [CommRing R] {N:Net R} (F:Packing N a B) (O:Ownership F d r)
  (s:Symbols B r) (small:d<a) (φ:TruncatedProbeMenu.Base→+*R) (live:0<a) (printed:Printed O.tiles s)
def rowProduct (g:Fin r) (x:ColBits O.tiles g):R:=
  ∏v:Vert F O g,table v.val (Kernel.binomial a:R)
    (fun e=>rowEmbed F O g (route O.tiles (Kernel.last a) g x) e.val)

include small φ live printed in
theorem shifted_rows (g:Fin r) (y:RowBits O.tiles g) (x:ColBits O.tiles g):
    (∏p,rows O.tiles s (Kernel.last a) (0:R) p g (packetBits O.tiles g (y,x) p))=
      factors O.tiles (Kernel.last a) (Kernel.binomial a:R) g y x:=by
  have mat:Matched (weights F.P (Kernel.last a) (0:R)) (Kernel.last a) (Kernel.binomial a:R):=
    PermissionUniversalMatrix.right φ F.P live
  have base:=packet (n:=0) O.tiles s small (Kernel.last a) (0:R) (Kernel.binomial a:R) mat printed g y x
  simpa only [show empty s d 0=baseline s from rfl,baseline_entry] using base

include φ live printed in
theorem column_zero (g:Fin r):
    contraction (SelectedRecurrence.childNet s small (Kernel.last a) (0:R) F O (baseline (n:=n) s) g)=
     ∑x:ColBits O.tiles g,retainedCol F O g x*rowProduct F O g x:=by
  classical
  rw [SelectedRecurrence.child_value,value,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro x _
  simp only [baseline_entry,shifted_rows F O s small φ live printed]
  rw [rowProduct,←product F O g (Kernel.last a) (Kernel.binomial a:R) x,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro y _;unfold inherited;ring

include φ live printed in
theorem column_source (k:Fin B) (u:Tile d) (b:Fin n) (apart:src s k u≠dst s k u):
    let g:=src s k u
    contraction (SelectedRecurrence.childNet s small (Kernel.last a) (0:R) F O (singleton s k u b) g)=
      ∑x:ColBits O.tiles g,retainedCol F O g x*rowProduct F O g x*
        measurement O.tiles k g u b.val (fun j=>x k j.1 j.2):=by
  classical
  dsimp only;rw [native s small (Kernel.last a) (0:R) F O k u b apart,Fintype.sum_prod_type,Finset.sum_comm]
  let g:=src s k u
  apply Finset.sum_congr rfl;intro x _
  simp only [shifted_rows F O s small φ live printed]
  rw [rowProduct,←product F O g (Kernel.last a) (Kernel.binomial a:R) x,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro y _
  dsimp only [inherited,packetBits,g];ring

end Paper7.FourCloneMoment.Mode
#print axioms Paper7.FourCloneMoment.Mode.column_zero
#print axioms Paper7.FourCloneMoment.Mode.column_source
