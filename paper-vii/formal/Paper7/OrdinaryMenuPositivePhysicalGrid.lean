import Paper7.OrdinaryMenuPositivePhysicalChange

/-! Read the complete positive physical probe at the supplied four original coordinates. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PositiveGrid
open NativeMesh NativeDfsSchedule NativeDfsActive NativeDfsLagrange.Original
open Layout Boundary.Literal CNFCloning PermissionModulusSchedule PermissionJetRingRegisters PhysicalDigits
attribute [local irreducible] PermissionModulusLift.lifted Payload.digit
variable {δ:ℕ} (three:3≤δ) (s:Large δ)

theorem source_bit (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t))
    (c:Fin (degree s.n.obj.v)) (i:Fin ((positiveShape s.n).width t)):
    let g:=Original.grid three (job three s)
    let q:=ticket three s t k
    (array g.f g.hm g.deg (g.ordinate q.1 q.2.val) 0 c.val).val.testBit i.val=
      Payload.digit (Payload.positive (positiveAt s.n t))
        (probe (positiveShape s.n) t k (positive_room s.n t)) 0 c.val i.val:=by
  exact (read_ticket three s (ticket three s t k) c.val i.val).trans (public_bit three s t k c.val i.val)

#print axioms listed
#print axioms clock
#print axioms many
#print axioms source_bit
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PositiveGrid
