import Paper7.OrdinaryMenuProbeValue
import Paper7.OrdinaryMenuSmallPhysicalDigits
import Paper7.OrdinaryMenuRootModulus

/-! The actual signed large-root ordinate and the small-root byte
language share one interpretation of a node, probe, field coordinate
and numerical output bit on the supplied ordinary physical graph. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.SignedGrid
open NativeMesh NativeDfsSchedule NativeDfsActive NativeDfsLagrange.Original
open Layout PermissionModulusSchedule PermissionJetRingRegisters PhysicalDigits
attribute [local irreducible] PermissionModulusLift.lifted NativePackets.deformation NativeNetwork.leftValue NativeNetwork.rightValue
  NativePackets.weights Placed.reduceAt Payload.digit
variable {δ:ℕ} (three:3≤δ) (j:RootJob δ)
private theorem arity:(signedShape j.l).a=(j.grid three).s.a:=(j.exponent three).symm
private theorem depth:(signedShape j.l).u=(j.grid three).z.u:=
  ((original_mesh j.l.p _ (Linear.file_level j.l)).2).trans (j.depth_ three).symm

def point (t:(signedShape j.l).Node):(j.grid three).z.points:=Payload.toPoint (arity three j) (depth three j) t

theorem listed (t:(signedShape j.l).Node):(point three j t).val.val=t.val.val:=
  Payload.toPoint_value (arity three j) (depth three j) t

theorem clock (t:(signedShape j.l).Node):(j.grid three).w (point three j t)=(signedShape j.l).width t:=
  Payload.toPoint_field (arity three j) (depth three j) t j.l.M (j.l.p.n+1) 7

theorem many (t:(signedShape j.l).Node):(j.grid three).count (point three j t)=(signedShape j.l).many t:=
  Payload.toPoint_field (arity three j) (depth three j) t j.l.M (j.l.p.n+1) 8

def ticket (t:(signedShape j.l).Node) (k:Fin ((signedShape j.l).many t)):j.Ticket three:=
  ⟨point three j t,Fin.cast (many three j t).symm k⟩

theorem read_ticket (q:j.Ticket three) (c i:ℕ):
    let g:=j.grid three
    let d:=j.probeData three q
    let node:=RootJob.mode (j.exponent three) q.1.val
    (array g.f g.hm g.deg (g.ordinate q.1 q.2.val) 0 c).val.testBit i=Payload.digit (Payload.signed j.l node) d 0 c i:=by
  let d:=j.probeData three q
  let node:=RootJob.mode (j.exponent three) q.1.val
  exact Payload.project (Payload.signed j.l node) d _ (j.value three q) 0 c i

#print axioms listed
#print axioms clock
#print axioms many
#print axioms read_ticket
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.SignedGrid
