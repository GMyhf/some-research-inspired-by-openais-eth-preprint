import Paper7.OrdinaryMenuPositivePhysicalData

/-! Match the true positive-root value at every supplied numeric address. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PositiveGrid
open NativeMesh NativeDfsSchedule NativeDfsActive NativeDfsLagrange.Original
open Layout Boundary.Literal CNFCloning PermissionModulusSchedule PermissionJetRingRegisters PhysicalDigits
attribute [local irreducible] PermissionModulusLift.lifted Payload.digit
variable {δ:ℕ} (three:3≤δ) (s:Large δ)

attribute [local irreducible] rootMode issued supplied

theorem public_bit (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t)) (c i:ℕ):
    Payload.digit (Payload.positive (atMode s.n (rootMode three s t))) (issued three s t k) 0 c i=
    Payload.digit (Payload.positive (atMode s.n t.val)) (supplied s.n t k) 0 c i:=
  Payload.change_probe (fun u=>Payload.positive (atMode s.n u)) (rootMode_eq three s t) (issued three s t k) (supplied s.n t k)
    (issued_degree three s t k) (issued_width three s t k) (issued_order three s t k) (issued_index three s t k) 0 c i

#print axioms public_bit
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PositiveGrid
