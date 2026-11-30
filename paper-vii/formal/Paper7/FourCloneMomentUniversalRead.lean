import Paper7.FourCloneMomentNativeDerivative
import Paper7.FourCloneMomentChangeNetwork

/-! An odd-denominator identity at the real first coefficient is
carried through the common 2-local integer network to the actual
low native Lagrange word. The source mode budget remains at its
original width throughout the downward projection. -/
noncomputable section
namespace Paper7.FourCloneMoment.NativeDerivative
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows SelectedPacket FinitePrecision
  TruncatedProbeMenu TrivSqZeroExt NativeProbes PaperRing
open scoped Classical BigOperators DualNumber Polynomial
set_option maxHeartbeats 60000
attribute [local irreducible] SelectedRecurrence.childNet NativeNetwork.contraction
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3) (σ:V→Bool)
  {A:Type} [CommRing A] {a B d r n:ℕ} (F:Packing (CNF.network G reg A σ) a B) (O:Ownership F d r)
  (s:Symbols B r) (sm:d<a) (t:Word (a+1)) (β:Address s d n)
abbrev in_ (R:Type) [CommRing R]:=CNF.inRing G reg σ F R
abbrev on_ (R:Type) [CommRing R]:=CNF.inChart G reg σ F O R
def dualValue (R:Type) [CommRing R]:DualNumber R:=
  whole (in_ G reg σ F (DualNumber R)) (on_ G reg σ F O (DualNumber R)) s sm t β ε
theorem universal {R:Type} [CommRing R] (κ:Base→+*R) (pr:Printed O.tiles s) (live:Active d t):
    ProbeMaps.dual κ (dualValue G reg σ F O s sm t β Base)=dualValue G reg σ F O s sm t β R:=by
  apply CNF.changed G reg σ (in_ G reg σ F (DualNumber Base)) (on_ G reg σ F O (DualNumber Base)) s sm t β (ProbeMaps.dual κ) _ _
  exact ProbeMaps.entries O.tiles s sm t κ (RingHom.id _) pr live β
theorem transfer {R:Type} [CommRing R] (κ:Base→+*R) (pr:Printed O.tiles s) (live:Active d t) (U:ℕ) (z:ℤ)
    (integer:(U:ℚ)*(dualValue G reg σ F O s sm t β ℚ).snd=(z:ℚ)):
    (U:R)*(dualValue G reg σ F O s sm t β R).snd=(z:R):=by
  let src:=dualValue G reg σ F O s sm t β Base
  let rat:=dualValue G reg σ F O s sm t β ℚ
  let dst_:=dualValue G reg σ F O s sm t β R
  have q:rationalMap src.snd=rat.snd:=congrArg TrivSqZeroExt.snd (universal G reg σ F O s sm t β rationalMap pr live)
  have lift_:(U:Base)*src.snd=(z:Base):=by
    apply rationalMap_injective;rw [map_mul,map_natCast,map_intCast,q];exact integer
  have v:κ src.snd=dst_.snd:=congrArg TrivSqZeroExt.snd (universal G reg σ F O s sm t β κ pr live)
  simpa only [map_mul,map_natCast,map_intCast,v] using congrArg κ lift_
end Paper7.FourCloneMoment.NativeDerivative
#print axioms Paper7.FourCloneMoment.NativeDerivative.transfer
