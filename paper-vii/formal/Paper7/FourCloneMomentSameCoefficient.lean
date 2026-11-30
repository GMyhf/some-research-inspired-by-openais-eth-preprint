import Paper7.FourCloneMomentFirstInRing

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
variable {ss p q:ℕ} (H:Packing (CNF.network G reg (WordAt ss p) σ) a B) (K:Ownership H d r)
  (pr:Printed K.tiles s) (live:Active d t) (room:q≤p) (order:p≤n+1)
def lowSeries:=NativeProbes.interpolate (fun j:Fin (q+1)=>TenMenu.bins ss q j.val)
   (fun j=>lower ss room (whole H K s sm t β (TenMenu.bins ss p j.val)))
include pr live order in
theorem point_lower (j:Fin (q+1)):
    lower ss room (whole H K s sm t β (TenMenu.bins ss p j.val))=
    whole (in_ G reg σ H (WordAt ss q)) (on_ G reg σ H K (WordAt ss q)) s sm t β (TenMenu.bins ss q j.val):=
  (projected s sm t β ss room H K pr live order j.val).trans (CNF.equal_images G reg σ H K s sm t β (lower ss room) _)
include pr live order in
theorem low_jet (sep:Separated (fun j:Fin (q+1)=>TenMenu.bins ss q j.val)):
    ProbeDerivative.jet (lowSeries G reg σ s sm t β H K room)=dualValue G reg σ H K s sm t β (WordAt ss q):=by
  let R:=WordAt ss q
  let L:=in_ G reg σ H R;let O':=on_ G reg σ H K R;let nodes:=fun j:Fin (q+1)=>TenMenu.bins ss q j.val
  have nil:(2:R)^(n+1)=0:=by
    obtain ⟨w,h⟩:=Nat.exists_eq_add_of_le (room.trans order);rw [h,pow_add,TenMenu.nil,zero_mul]
  let read_:=fun x:Fin (q+1)→R=>ProbeDerivative.jet (NativeProbes.interpolate nodes x)
  have exact_:=in_ring G reg σ H K s sm t β (into ss q) q (TenMenu.nil ss q) nil nodes sep pr live
  exact (congrArg read_ (funext (point_lower G reg σ s sm t β H K pr live room order))).trans exact_
include pr live order in
theorem true_register (sep:Separated (fun j:Fin (q+1)=>TenMenu.bins ss q j.val)) (U:ℕ) (z:ℤ)
    (integer:(U:ℚ)*(dualValue G reg σ H K s sm t β ℚ).snd=(z:ℚ)):
    (U:WordAt ss q)*(lowSeries G reg σ s sm t β H K room).coeff 1=(z:WordAt ss q):=by
  have actual:((lowSeries G reg σ s sm t β H K room).coeff 1)=((dualValue G reg σ H K s sm t β (WordAt ss q)).snd):=
    congrArg TrivSqZeroExt.snd (low_jet G reg σ s sm t β H K pr live room order sep)
  rw [actual];exact transfer G reg σ H K s sm t β (into ss q) pr live U z integer
end Paper7.FourCloneMoment.NativeDerivative
#print axioms Paper7.FourCloneMoment.NativeDerivative.true_register
