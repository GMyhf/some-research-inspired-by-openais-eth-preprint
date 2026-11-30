import Paper7.FourCloneMomentUniversalRead

/-! Isolate the change of original coefficient ring before applying it at
concrete lifted moduli. The geometry and complete address stay fixed. -/
noncomputable section
namespace Paper7.FourCloneMoment.NativeDerivative
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows FinitePrecision
  TruncatedProbeMenu TrivSqZeroExt NativeProbes PaperRing
open scoped Classical BigOperators DualNumber Polynomial
set_option maxHeartbeats 120000
attribute [local irreducible] SelectedRecurrence.childNet NativeNetwork.contraction
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3) (σ:V→Bool)
  {A R:Type} [CommRing A] [CommRing R] {a B d r n:ℕ} (F:Packing (CNF.network G reg A σ) a B) (O:Ownership F d r)
  (s:Symbols B r) (sm:d<a) (t:Word (a+1)) (β:Address s d n)
theorem in_ring (κ:Base→+*R) (p:ℕ) (wp:(2:R)^p=0) (nil:(2:R)^(n+1)=0) (nodes:Fin (p+1)→R)
    (sep:Separated nodes) (pr:Printed O.tiles s) (live:Active d t):
    ProbeDerivative.jet (NativeProbes.interpolate nodes (fun j=>whole (in_ G reg σ F R) (on_ G reg σ F O R) s sm t β (nodes j)))=
    dualValue G reg σ F O s sm t β R:=by
  let L:=in_ G reg σ F R;let Y:=on_ G reg σ F O R
  have head:=first L Y s sm t β κ p wp nil nodes sep pr live
  exact head.trans (CNF.equal_images G reg σ L Y s sm t β (inlHom R R) ε)
end Paper7.FourCloneMoment.NativeDerivative
#print axioms Paper7.FourCloneMoment.NativeDerivative.in_ring
