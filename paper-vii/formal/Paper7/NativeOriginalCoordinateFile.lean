import Paper7.NativeCauchyTransport
import Paper7.NativeCauchyModeBinaryFile

/-! Input cells are the original immutable two-level native coordinates.
The ordinary machine therefore receives exactly the original word file. -/
namespace Paper7.NativeWordJet
open Polynomial FinitePrecision PermissionJetRingRegisters PermissionCoordinateAlgebra
open scoped Polynomial

noncomputable def originalArray (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    {n:ℕ} (degree:f.natDegree=n+1) {w ell:ℕ}
    (x:NativeWords.Word (NativeOrder.Coeff f ell) w) (q i:ℕ):Word w:=
  at_ (fun j:Fin ell=>at_ (fun a:Fin (n+1)=>
    NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w
      ((finCongr degree).symm a,j) x) i) q

theorem original_array (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    {n:ℕ} (degree:f.natDegree=n+1) {w ell:ℕ}
    (x:NativeWords.Word (NativeOrder.Coeff f ell) w):
    array f hm degree (equiv (AdjoinRoot f) w ell x)=originalArray f hm degree x:=by
  funext q i
  unfold array PermissionCoordinateJet.entry originalArray
  congr 1
  funext j
  congr 1
  funext a
  exact original_coordinate f hm degree w ell x a j

#print axioms original_array
end Paper7.NativeWordJet
