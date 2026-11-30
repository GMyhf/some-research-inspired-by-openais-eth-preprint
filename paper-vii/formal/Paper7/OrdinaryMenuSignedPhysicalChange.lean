import Paper7.OrdinaryMenuSignedPhysicalData

/-! Read the same bit after giving the physical probe its original public four coordinates. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.SignedGrid
open NativeMesh NativeDfsSchedule NativeDfsActive NativeDfsLagrange.Original
open Layout PermissionModulusSchedule PermissionJetRingRegisters PhysicalDigits
attribute [local irreducible] PermissionModulusLift.lifted Payload.digit
variable {δ:ℕ} (three:3≤δ) (j:RootJob δ)

attribute [local irreducible] rootMode issued supplied

theorem public_bit (t:(signedShape j.l).Node) (k:Fin ((signedShape j.l).many t)) (c i:ℕ):
    Payload.digit (Payload.signed j.l (rootMode three j t)) (issued three j t k) 0 c i=
    Payload.digit (Payload.signed j.l t.val) (supplied j.l t k) 0 c i:=
  Payload.change_probe (Payload.signed j.l) (rootMode_eq three j t) (issued three j t k) (supplied j.l t k)
    (issued_degree three j t k) (issued_width three j t k) (issued_order three j t k) (issued_index three j t k) 0 c i

#print axioms public_bit
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.SignedGrid
