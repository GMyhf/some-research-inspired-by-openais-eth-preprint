import Paper7.OrdinaryMenuSignedPhysicalTickets
import Paper7.OrdinaryMenuPhysicalAddressFields

/-! Numeric equality of the four public fields before and after the actual root ticket is issued. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.SignedGrid
open NativeMesh NativeDfsSchedule NativeDfsActive NativeDfsLagrange.Original
open Layout PermissionModulusSchedule PermissionJetRingRegisters PhysicalDigits
attribute [local irreducible] PermissionModulusLift.lifted Payload.digit
variable {δ:ℕ} (three:3≤δ) (j:RootJob δ)

def rootMode (t:(signedShape j.l).Node):FinitePrecision.Word (j.l.a+1):=
  RootJob.mode (j.exponent three) (point three j t).val

def issued (t:(signedShape j.l).Node) (k:Fin ((signedShape j.l).many t)):Probe.Data:=
  j.probeData three (ticket three j t k)

def supplied (l:Layout) (t:(signedShape l).Node) (k:Fin ((signedShape l).many t)):Probe.Data:=
  probe (signedShape l) t k (signed_room l t)

theorem rootMode_eq (t:(signedShape j.l).Node):rootMode three j t=t.val:=by
  apply ZMod.val_injective
  exact (RootJob.mode_val (j.exponent three) (point three j t).val).trans (listed three j t)

theorem issued_degree (t:(signedShape j.l).Node) (k:Fin ((signedShape j.l).many t)):
    degree (issued three j t k).s=degree (supplied j.l t k).s:=j.l.actual_degree δ j.cut

theorem issued_width (t:(signedShape j.l).Node) (k:Fin ((signedShape j.l).many t)):
    (issued three j t k).w=(supplied j.l t k).w:=clock three j t

theorem issued_order (t:(signedShape j.l).Node) (k:Fin ((signedShape j.l).many t)):
    (issued three j t k).ell=(supplied j.l t k).ell:=rfl

set_option maxHeartbeats 20000 in
private theorem grid_index (q:j.Ticket three):(j.probeData three q).i=q.2.val:=rfl

set_option maxHeartbeats 20000 in
private theorem source_index (h:Shape) (t:h.Node) (k:Fin (h.many t)) (fit:h.many t≤2^degree h.s):
    (probe h t k fit).i=k.val:=rfl

set_option maxHeartbeats 20000 in
theorem ticket_index (t:(signedShape j.l).Node) (k:Fin ((signedShape j.l).many t)):
    (ticket three j t k).2.val=k.val:=
  Explicit.AddressFields.ticket_number (fun u=>(j.grid three).count u) (point three j t) (many three j t).symm k

set_option maxHeartbeats 30000 in
theorem issued_index (t:(signedShape j.l).Node) (k:Fin ((signedShape j.l).many t)):
    (issued three j t k).i=(supplied j.l t k).i:=
  (grid_index three j (ticket three j t k)).trans
    ((ticket_index three j t k).trans (source_index (signedShape j.l) t k (signed_room j.l t)).symm)

#print axioms rootMode_eq
#print axioms issued_degree
#print axioms issued_width
#print axioms issued_order
#print axioms issued_index
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.SignedGrid
