import Paper7.OrdinaryMenuPhysicalProbeValue
import Paper7.OrdinaryMenuSmallPhysicalDigits
import Paper7.OrdinaryMenuBoundaryRootGrid

/-! One positive-only physical interpretation of every legal query,
with the actual record count and full deformation, also above the size
where the complete polynomial-time question list is issued. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PositiveGrid
open NativeMesh NativeDfsSchedule NativeDfsActive NativeDfsLagrange.Original
open Layout Boundary.Literal CNFCloning PermissionModulusSchedule PermissionJetRingRegisters PhysicalDigits

attribute [local irreducible] PermissionModulusLift.lifted NativePackets.deformation NativeNetwork.leftValue NativeNetwork.rightValue
  NativePackets.weights Placed.reduceAt Payload.digit

structure Large (δ:ℕ) where
  n:Physical
  occurrence:∀v,Fintype.card (Fiber n.p.F v)≤δ
  ready:minimum δ≤lam n.p
variable {δ:ℕ} (three:3≤δ) (s:Large δ)

def job:RootJob δ:=⟨layoutOf s.n.p δ three s.occurrence ((Nat.le_max_left _ _).trans s.ready),s.occurrence,s.ready⟩
private theorem arity:(positiveShape s.n).a=(Original.grid three (job three s)).s.a:=
  (Original.exponent three (job three s)).symm
private theorem depth:(positiveShape s.n).u=(Original.grid three (job three s)).z.u:=
  ((original_mesh s.n.p _ (Positive.file_level s.n)).2).trans (Original.depth three (job three s)).symm

theorem edges:s.n.obj.m=(job three s).l.M:=Original.mass (job three s) three
theorem basis:degree (job three s).l.scale=degree s.n.obj.v:=by
  change degree (2^lam s.n.p)=degree s.n.obj.v
  exact (congrArg (fun k:ℕ=>degree (2^k)) (Positive.file_level s.n).symm).trans (positive_degree s.n)

def point (t:(positiveShape s.n).Node):(Original.grid three (job three s)).z.points:=
  Payload.toPoint (arity three s) (depth three s) t

theorem listed (t:(positiveShape s.n).Node):(point three s t).val.val=t.val.val:=
  Payload.toPoint_value (arity three s) (depth three s) t

theorem sheet (t:(positiveShape s.n).Node) (k:Fin 9):
    Point.sheet (job three s).l.M (s.n.p.n+1) (point three s t) k=Point.sheet s.n.obj.m (s.n.p.n+1) t k:=
  (Payload.toPoint_field (arity three s) (depth three s) t (job three s).l.M (s.n.p.n+1) k).trans
    (congrArg (fun m=>Point.sheet m (s.n.p.n+1) t k) (edges three s).symm)

theorem clock (t:(positiveShape s.n).Node):
    (Original.grid three (job three s)).w (point three s t)=(positiveShape s.n).width t:=sheet three s t 7

theorem many (t:(positiveShape s.n).Node):
    (Original.grid three (job three s)).count (point three s t)=(positiveShape s.n).many t:=sheet three s t 8

def ticket (t:(positiveShape s.n).Node) (k:Fin ((positiveShape s.n).many t)):Original.Ticket three (job three s):=
  ⟨point three s t,Fin.cast (many three s t).symm k⟩

def atMode (n:Physical) (t:FinitePrecision.Word (ar n.p+1)):Physical:={n with t:=t}

private theorem value_family (n:Physical) (d:Probe.Data) (t:FinitePrecision.Word (ar n.p+1)):
    Payload.positive {n with d:=d,t:=t}=Payload.positive (atMode n t) := rfl

theorem read_ticket (q:Original.Ticket three (job three s)) (c i:ℕ):
    let j:=job three s
    let g:=Original.grid three j
    let d:=Original.data_ three j q
    let node:=RootJob.mode (Original.exponent three j) q.1.val
    (array g.f g.hm g.deg (g.ordinate q.1 q.2.val) 0 c).val.testBit i=
      Payload.digit (Payload.positive (atMode s.n node)) d 0 c i:=by
  let j:=job three s
  let d:=Original.data_ three j q
  let node:=RootJob.mode (Original.exponent three j) q.1.val
  let actual:Physical:=(Original.sample three j q).physical
  have same:actual={s.n with d:=d,t:=node}:=rfl
  have family:Payload.positive actual=Payload.positive (atMode s.n node):=
    (congrArg Payload.positive same).trans (value_family s.n d node)
  have y:=(Original.value three j q).trans (Payload.positive_target actual).symm
  exact (Payload.project (Payload.positive actual) d _ y 0 c i).trans
    (congrArg (fun F=>Payload.digit F d 0 c i) family)

#print axioms read_ticket
#print axioms listed
#print axioms clock
#print axioms many
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PositiveGrid
