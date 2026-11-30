import Paper7.OrdinaryMenuDiagonalLiteralFrozen
import Paper7.OrdinaryMenuDeclaredDigits
import Paper7.OrdinaryMenuLiteralSignedSize

/-! The two layouts of one quadratic file use its actual logarithmic
clock on every old sign instance. The node of shifted value one is a
retained node of that clock and its posted width covers all a+1 bits. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeCauchy NativeMesh NativePole NativeShadow SourceSeats
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuPublic OrdinaryMenuCore.Padded
open OrdinaryMenuThreshold.CountSchedule
open scoped Classical
variable {X R S:Type} [Fintype X] [CommRing R] [CommRing S] (H:Geometry X)
abbrev lam_:=Schedule.lam (records_ H.shape) (incidences_ H.shape)
abbrev depth_:=H.lam_/131072
abbrev mass_:=Observations.mass (H.k+2) (batches_ H.shape)
theorem wire_total:H.mass_=PermissionUniversalSchedule.mass H.lam_:=by
  let T:=H.tensors (R:=ℤ) H.shape
  exact OrdinaryMenuDiagonal.exact_size H.owner (records_ H.shape) H.k H.active T
theorem original_clock:0<H.depth_ ∧ H.depth_≤H.k+2 ∧ H.depth_≤H.mass_:=by
  have d:2*H.depth_=H.k+2:=H.active
  have exp:H.lam_-2<2^(H.lam_-2):=Nat.lt_two_pow_self
  rw [H.wire_total]
  change 0<H.lam_/131072 ∧ H.lam_/131072≤H.k+2 ∧ H.lam_/131072≤3*2^(H.lam_-2)
  change 2*(H.lam_/131072)=H.k+2 at d
  omega
variable (G:CNF X) (eq_:incidences H.shape=incidences G)
abbrev signedFile:=OrdinaryMenuCore.Padded.host G (signs_ H.shape H.k H.name)
include eq_ in
theorem clock_from_file:Nat.clog 2 (size (H.signedFile G))=H.lam_:=by
  rw [show size (H.signedFile G)=size (file H.shape H.k H.name) from signed_size eq_ _ _]
  exact (printed_bounds H.shape H.k H.active H.name).2.2.1
private theorem plus_gap:gap (origin (H.k+2)) (origin (H.k+2)+1)=-1:=by
  have t:=MeshRatio.plus_node (show 0<H.k+2 by omega)
  unfold node gap at t
  unfold gap
  omega
def meshOne:Points (H.k+2) H.depth_:=⟨origin (H.k+2)+1,by
  constructor
  · intro e
    have wrong:=H.plus_gap
    rw [e] at wrong
    simp [gap] at wrong
  · rw [NativePole.level_odd (show Odd (gap (origin (H.k+2)) (origin (H.k+2)+1)) by rw [H.plus_gap];exact ⟨-1,by norm_num⟩)]
    exact H.original_clock.1⟩
theorem one_level:NativePole.level (origin (H.k+2)) H.meshOne.val=0:=
  NativePole.level_odd (show Odd (gap (origin (H.k+2)) (origin (H.k+2)+1)) by rw [H.plus_gap];exact ⟨-1,by norm_num⟩)
variable (nodes:Points (H.k+2) H.depth_→Fin (H.mass_*(2^(H.k+2+1)-1)+1)→S)
  (sep:∀t,NativeProbes.Separated (nodes t))
def exposedNative:=H.exposingRoot (R:=R) G eq_ H.original_clock.1 H.original_clock.2.1 H.original_clock.2.2 nodes sep
def hiddenNative:=H.hidingRoot (R:=R) G eq_ H.original_clock.1 H.original_clock.2.1 H.original_clock.2.2 nodes sep
theorem same_nodes (t:Points (H.k+2) H.depth_) (j:Fin (H.mass_*(2^(H.k+2+1)-1)+1)):
    (H.exposedNative (R:=R) G eq_ nodes sep).probes t j=nodes t j ∧ (H.hiddenNative (R:=R) G eq_ nodes sep).probes t j=nodes t j:=
  ⟨rfl,rfl⟩
theorem available (q:ℕ) (t:Points (H.k+2) H.depth_):
    H.k+2+1≤(H.exposedNative (R:=R) G eq_ nodes sep).index q t+1:=by
  have wide:= (H.exposedNative (R:=R) G eq_ nodes sep).declared_width q t
  change 8*H.mass_<(H.exposedNative (R:=R) G eq_ nodes sep).index q t+1 at wide
  have d:2*H.depth_=H.k+2:=H.active
  have bound:=H.original_clock.2.2
  omega
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.clock_from_file
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.meshOne
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.exposedNative
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.available
