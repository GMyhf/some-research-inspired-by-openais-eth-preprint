import Paper7.OrdinaryMenuDiagonalPrintedProbe
import Paper7.OrdinaryMenuPhysicalModulus

/-! The dyadic size used to print the reflected public probe directory
gives exactly the first irreducible mask, lifted modulus and every named
point of the actual signed padded formula. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeMesh NativeShadow NativeOrder NativeScalar TruncatedProbeMenu
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuPublic
open OrdinaryMenuThreshold.CountSchedule PermissionModulusSchedule OrdinaryMenuDecode
open scoped Classical Polynomial
variable {X:Type} [Fintype X] (H:Geometry X) (G:CNF X) (eq_:incidences H.shape=incidences G)
abbrev actualSize:=size (H.signedFile G)
include eq_ in
theorem measured_degree:degree H.fieldScale=degree (H.actualSize G):=by
  have clk:=H.clock_from_file G eq_
  have big:2≤H.actualSize G:=by
    by_contra! small
    have z:=Nat.clog_mono_right 2 (show H.actualSize G≤1 by omega)
    rw [Nat.clog_one_right] at z
    have active_:=H.original_clock.1
    change 0<H.lam_/131072 at active_
    change Nat.clog 2 (H.actualSize G)=H.lam_ at clk
    omega
  change degree (2^H.lam_)=degree (H.actualSize G)
  rw [←clk]
  exact dyadic_degree big
include eq_ in
theorem measured_modulus:PermissionModulusOriginal.number H.fieldScale=PermissionModulusOriginal.number (H.actualSize G) ∧
    H.spec.f=(originalSpec (H.actualSize G)).f:=
  ⟨number_equal (H.measured_degree G eq_),identical (H.measured_degree G eq_)⟩

def pointValue (f:Polynomial Base) (d i:ℕ):Coeff f 1:=
  algebraMap (AdjoinRoot f) (Coeff f 1) (AdjoinRoot.mk f (PermissionModulusPoints.poly d i))

include eq_ in
theorem measured_point (t:Points (H.k+2) H.depth_) (j:Fin H.probeCount):
    HEq (H.nativePoints t j) (pointValue (originalSpec (H.actualSize G)).f (degree (H.actualSize G)) j.val):=by
  change HEq (pointValue H.spec.f (degree H.fieldScale) j.val) _
  rw [(H.measured_modulus G eq_).2,H.measured_degree G eq_]
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.measured_modulus
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.measured_point
