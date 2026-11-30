import Paper7.OrdinaryMenuPositivePhysicalTickets

/-! Original mode, physical degree, nominal width, scalar order, and probe ordinal in a positive root ticket. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PositiveGrid
open NativeMesh NativeDfsSchedule NativeDfsActive NativeDfsLagrange.Original
open Layout Boundary.Literal CNFCloning PermissionModulusSchedule PermissionJetRingRegisters PhysicalDigits
attribute [local irreducible] PermissionModulusLift.lifted Payload.digit
variable {δ:ℕ} (three:3≤δ) (s:Large δ)

def rootMode (t:(positiveShape s.n).Node):FinitePrecision.Word (ar s.n.p+1):=
  RootJob.mode (Original.exponent three (job three s)) (point three s t).val

def issued (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t)):Probe.Data:=
  Original.data_ three (job three s) (ticket three s t k)

def supplied (n:Physical) (t:(positiveShape n).Node) (k:Fin ((positiveShape n).many t)):Probe.Data:=
  probe (positiveShape n) t k (positive_room n t)

theorem rootMode_eq (t:(positiveShape s.n).Node):rootMode three s t=t.val:=by
  apply ZMod.val_injective
  exact (RootJob.mode_val (Original.exponent three (job three s)) (point three s t).val).trans (listed three s t)

theorem issued_degree (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t)):
    degree (issued three s t k).s=degree (supplied s.n t k).s:=basis three s

theorem issued_width (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t)):
    (issued three s t k).w=(supplied s.n t k).w:=clock three s t

theorem issued_order (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t)):
    (issued three s t k).ell=(supplied s.n t k).ell:=rfl

set_option maxHeartbeats 20000 in
private theorem grid_index (q:Original.Ticket three (job three s)):(Original.data_ three (job three s) q).i=q.2.val:=rfl

set_option maxHeartbeats 20000 in
private theorem source_index (h:Shape) (t:h.Node) (k:Fin (h.many t)) (fit:h.many t≤2^degree h.s):
    (probe h t k fit).i=k.val:=rfl

private theorem numbered {X:Type} (N:X→ℕ) (x:X) {n:ℕ} (h:n=N x) (k:Fin n):
    (⟨x,Fin.cast h k⟩:(y:X)×Fin (N y)).2.val=k.val:=Fin.coe_cast h k

set_option maxHeartbeats 20000 in
theorem ticket_index (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t)):
    (ticket three s t k).2.val=k.val:=
  numbered (fun u=>(Original.grid three (job three s)).count u) (point three s t) (many three s t).symm k

set_option maxHeartbeats 30000 in
theorem issued_index (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t)):
    (issued three s t k).i=(supplied s.n t k).i:=
  (grid_index three s (ticket three s t k)).trans
    ((ticket_index three s t k).trans (source_index (positiveShape s.n) t k (positive_room s.n t)).symm)

#print axioms rootMode_eq
#print axioms issued_degree
#print axioms issued_width
#print axioms issued_order
#print axioms issued_index
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PositiveGrid
