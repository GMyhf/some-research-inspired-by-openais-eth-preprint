import Paper7.FourCloneMomentMapEntry
import Paper7.FourCloneMomentTenMenu
import Paper7.AlgebraNativeWordCoordinates

/-! The first Lagrange coefficient read from the finite original
registers is their genuine infinitesimal specialization, including
the original nested finite ring and the high-to-low precision map. -/
noncomputable section
namespace Paper7.FourCloneMoment.NativeDerivative
open FinitePrecision NativeNetwork NativeCauchy NativePackets NativeTiles SelectedRows ModeLabels
  TruncatedProbeMenu NativeProbes TrivSqZeroExt Polynomial NativePacketSum SelectedPacket
open scoped BigOperators Polynomial DualNumber Classical
variable {R:Type} [CommRing R] {a B d r n:ℕ} {N:Net R} (F:Packing N a B) (O:Ownership F d r)
  (s:Symbols B r) (sm:d<a) (t:Word (a+1)) (β:Address s d n)
def whole {A:Type} [CommRing A] {M:Net A} (F:Packing M a B) (O:Ownership F d r) (s:Symbols B r)
    (sm:d<a) (t:Word (a+1)) (β:Address s d n) (z:A):=∏g,contraction (SelectedRecurrence.childNet s sm t z F O β g)
theorem into_node {S:Type} [CommRing S] (f:R→+*S) (κ:Base→+*R) (record:Printed O.tiles s) (live:Active d t)
    (nil:(2:R)^(n+1)=0) (z:R):
    f (whole F O s sm t β z)=whole (ProbeMaps.packing F f) (ProbeMaps.owns F O f) s sm t β (f z):=
  ProbeMaps.whole s sm t F O f z (f z) β (NativeReduction.entry_map O.tiles f κ s sm t z record live nil β)
theorem first (κ:Base→+*R) (p:ℕ) (wp:(2:R)^p=0) (nil:(2:R)^(n+1)=0) (nodes:Fin (p+1)→R)
    (sep:Separated nodes) (pr:Printed O.tiles s) (live:Active d t):
    let Q:=NativeProbes.interpolate nodes (fun j=>whole F O s sm t β (nodes j))
    ProbeDerivative.jet Q=whole (ProbeMaps.packing F (inlHom R R)) (ProbeMaps.owns F O (inlHom R R)) s sm t β (ε:DualNumber R):=by
  let iota:=inlHom R R
  let F':=ProbeMaps.packing F iota;let O':=ProbeMaps.owns F O iota
  let source:=whole F O s sm t β
  let shadow:=whole F' O' s sm t β
  obtain ⟨H,deg,values⟩:=ProbePolynomials.whole s sm t κ p wp F O pr live β
  have true_:(fun j=>source (nodes j))=(fun j=>H.eval (nodes j)):=funext (fun _=>(values _).symm)
  have eq_:NativeProbes.interpolate nodes (fun j=>source (nodes j))=H:=true_ ▸ interpolate_exact nodes sep H (Nat.lt_succ_of_le deg)
  have nil':(2:DualNumber R)^p=0:=by simpa only [map_pow,map_ofNat,map_zero] using congrArg iota wp
  obtain ⟨K,bnd,at_⟩:=ProbePolynomials.whole s sm t (iota.comp κ) p nil' F' O' pr live β
  have distinct:Separated (fun i=>iota (nodes i)):=by
    intro i j diff;simpa only [←map_sub] using (sep i j diff).map iota
  have eqK:H.map iota=K:=by
    apply injective_evaluation (fun i=>iota (nodes i)) distinct _ _ ((natDegree_map_le).trans_lt (Nat.lt_succ_of_le deg)) (Nat.lt_succ_of_le bnd)
    intro j;rw [eval_map,eval₂_at_apply,values,at_]
    exact into_node F O s sm t β iota κ pr live nil (nodes j)
  change ProbeDerivative.jet (NativeProbes.interpolate nodes (fun j=>source (nodes j)))=shadow ε
  rw [eq_,ProbeDerivative.jet_eval,eqK,at_];rfl
open PaperRing
def lower (s:ℕ) {q p:ℕ} (room:q≤p):WordAt s p→+*WordAt s q:=
  NativeOrder.jetMap (NativeFinite.down (A:=AdjoinRoot (PermissionModulusLift.lifted s)) room) 1
theorem point (s j:ℕ) {q p:ℕ} (room:q≤p):
    lower s room (TenMenu.bins s p j)=TenMenu.bins s q j:=by
  unfold lower TenMenu.bins NativeDfsProbe.node PermissionModulusUnitDifference.sample NativeOrder.jetMap
  rw [AdjoinRoot.lift_of];rfl
theorem projected (s_:ℕ) {q w:ℕ} (room:q≤w) {H:Net (WordAt s_ w)} (F:Packing H a B) (O:Ownership F d r)
    (pr:Printed O.tiles s) (live:Active d t) (order:w≤n+1) (j:ℕ):
    lower s_ room (whole F O s sm t β (TenMenu.bins s_ w j))=
      whole (ProbeMaps.packing F (lower s_ room)) (ProbeMaps.owns F O (lower s_ room)) s sm t β (TenMenu.bins s_ q j):=by
  have nil:(2:WordAt s_ w)^(n+1)=0:=by
    obtain ⟨k,h⟩:=Nat.exists_eq_add_of_le order;rw [h,pow_add,TenMenu.nil,zero_mul]
  rw [←point s_ j room];exact into_node F O s sm t β (lower s_ room) (into s_ w) pr live nil _
end Paper7.FourCloneMoment.NativeDerivative
#print axioms Paper7.FourCloneMoment.NativeDerivative.first
#print axioms Paper7.FourCloneMoment.NativeDerivative.projected
