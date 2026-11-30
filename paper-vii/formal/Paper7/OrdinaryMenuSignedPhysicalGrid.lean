import Paper7.OrdinaryMenuSignedPhysicalChange

/-! Exact numerical field bit of the original signed root at every permitted public point. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.SignedGrid
open NativeMesh NativeDfsSchedule NativeDfsActive NativeDfsLagrange.Original
open Layout PermissionModulusSchedule PermissionJetRingRegisters PhysicalDigits
attribute [local irreducible] PermissionModulusLift.lifted Payload.digit
variable {δ:ℕ} (three:3≤δ) (j:RootJob δ)

theorem source_bit (t:(signedShape j.l).Node) (k:Fin ((signedShape j.l).many t))
    (c:Fin (degree j.l.variables_)) (i:Fin ((signedShape j.l).width t)):
    let g:=j.grid three
    let q:=ticket three j t k
    (array g.f g.hm g.deg (g.ordinate q.1 q.2.val) 0 c.val).val.testBit i.val=
      Payload.digit (Payload.signed j.l t.val) (probe (signedShape j.l) t k (signed_room j.l t)) 0 c.val i.val:=by
  exact (read_ticket three j (ticket three j t k) c.val i.val).trans (public_bit three j t k c.val i.val)

#print axioms listed
#print axioms clock
#print axioms many
#print axioms source_bit
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.SignedGrid
