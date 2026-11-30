import Paper7.PrecisionTransportSharedRow
import Paper7.AlgebraNativeInputWords

/-! A literally identical public call appearing in a shared DAG can
serve its actual requesting widths from a single execution at their
maximum. The identity holds for every numerical valuation, including
all raw Boolean signs in the ordinary clause instance. -/
noncomputable section
namespace Paper7.NativeShadow.Run
open NativeNetwork NativeFinite NativeRow
open scoped Classical
variable {S A B R K J:Type} [CommRing S] [CommRing A] [CommRing B] [CommRing R] [CommRing K]
  [Algebra ℚ R] [Algebra ℚ K] [Algebra TruncatedProbeMenu.Base B] [Fintype J]
  (b:Module.Basis J TruncatedProbeMenu.Base B) {D:Order S A R} (D':Order S B K) (f:A→+*B)
  {H p:ℕ} {N:Net A}
theorem input_down (T:Run D H p N) {v w:ℕ} (vw:v≤w):
    down vw (inputWords b D' f T w)=inputWords b D' f T v:=by
  induction T generalizing v w with
  | leaf p N small=>
    change down vw (leafWord (revalue f N) w)=leafWord (revalue f N) v
    rw [leafWord_reduce,leafWord_reduce,down_reduce]
  | active p N on G kids ih=>
    apply (G.revalue (fun _=>0:A→B)).common_return D' b p vw
    intro t j β g;exact ih t j β g (G.work_mono p vw t)
theorem shared_requests (T:Run D H p N) (widths:Finset ℕ) (v:ℕ) (hv:v∈widths):
    down (Finset.le_sup (f:=id) hv) (inputWords b D' f T (widths.sup id))=
      inputWords b D' f T v:=input_down b D' f T _
end Paper7.NativeShadow.Run
#print axioms Paper7.NativeShadow.Run.shared_requests
