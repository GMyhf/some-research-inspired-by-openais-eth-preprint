import Paper7.DenseBirthMeasures
import Paper7.DenseAddressedStream
import Paper7.DenseChildOriginalFactors
import Paper7.DenseMeshInputs

/-! A specified root request uses its retained native node, original
group, probe ordinal and screened address. Only the untouched parent
and its two numerical creation-width banks are present at input. -/
noncomputable section
namespace Paper7.DenseChild
open DenseCreation NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsActive NativeDfsNetwork NativeDfsNetwork.PacketPorts NativePhysicalSlots.Packing
open MainUniform MainUniform.Numbers DensePacketRing
open scoped BigOperators
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 700000

structure At where
  root : Root
  t : root.parent.points
  g : Fin 64
  applies : Directory.charge (root.base.site.V+root.base.site.H) root.base.site.E ≤ Directory.charge root.base.rootV root.base.rootE
  depth : root.base.site.depth+1<2^root.parent.B
  j : Fin ((root.point t).q.sheet 8)
def At.group (q:At) : Group := ⟨(q.root.point q.t).q,q.g,q.applies,q.depth⟩
def At.visit (q:At) : Visit := ⟨q.group,q.j.val,q.j.isLt,q.root.bound⟩
section AddressType
attribute [local irreducible] Visit.menu At.visit
structure Address where
  from_ : At
  β : from_.visit.menu
end AddressType
abbrev Address.root (z:Address):=z.from_.root
abbrev Address.S (z:Address):=z.root.base.site.scale
abbrev Address.w (z:Address):=z.from_.visit.w
abbrev Address.m (z:Address):=z.root.base.site.E
abbrev Address.g (z:Address):=z.from_.group
abbrev Address.L (z:Address):=z.root.L
abbrev Address.R (z:Address):=z.root.R
theorem Address.positive (z:Address):0<z.w:=Nat.add_pos_left z.root.positive _
def Address.ticket (z:Address):Ticket:=⟨z.from_.visit,z.positive,z.β⟩
def Address.source (z:Address):=pair z.ticket.file (pair z.L.source z.R.source)
def Address.known (z:Address):=pair z.ticket.file (pair z.L.fullSource z.R.fullSource)
theorem Address.acquire : Computes source known:=
  (copy source).computes.first.both (((copy source).computes.second.first.then_ (SideInput.stored.reindex L)).both
    ((copy source).computes.second.second.then_ (SideInput.stored.reindex R)))

section Names
attribute [local irreducible] Ticket.names
abbrev Packet := (z:Address) × Fin z.ticket.names
end Names
def Packet.birth (x:Packet):Birth:=⟨x.1.ticket,x.2⟩
abbrev Packet.raw (x:Packet):=pair (birthFile x.birth) (pair x.1.L.fullSource x.1.R.fullSource)
def Packet.sample (x:Packet) (h:ℕ):Sample:=⟨x.birth,h⟩
abbrev Packet.E (x:Packet):=x.1.m
abbrev Packet.Ring (x:Packet):=Element x.1.S x.1.w 1
theorem Packet.has_edges (x:Packet):0<x.E:=(Nat.zero_le _).trans_lt x.1.g.s.active
abbrev Packet.edge (x:Packet) (j:ℕ) : Fin x.E:=⟨(j-1)%x.E,Nat.mod_lt _ x.has_edges⟩
abbrev Packet.req (x:Packet) (h:ℕ):=(x.sample h).created.req
def Packet.hit (x:Packet) (rowSide:Bool) (i:Fin x.E) := present rowSide x.birth.x x.birth.y x.birth.q.d x.birth.q.g x.birth.p i
def Packet.localFactor (x:Packet) (h j:ℕ) : x.Ring :=
  let r:=x.req h
  let i:=x.edge j
  if j=0 then (x.sample h).created.entry else if j-1<x.E then
    (if x.hit false i then (x.1.L.weighed x.1.w i (r.Y i):x.Ring) else 1)
  else if x.hit true i then (x.1.R.weighed x.1.w i (r.X i):x.Ring) else 1

def Packet.calculation (x:Packet) : LocalSum where
  s:=x.1.S
  w:=x.1.w
  ell:=1
  factors:=1+(x.E+x.E)
  maskBits:=x.birth.ports.length
  data:=x.raw
  term:=fun h j=>x.localFactor h j.val
  fuel:=(x.sample 0).gas
  fuel_pos:=Nat.zero_lt_succ _

theorem Packet.entry_bytes (x:Packet) (h:ℕ) :
    (x.sample h).created.result=block x.1.S x.1.w 1 (x.sample h).created.entry:=by
  let s:=x.1.S
  let a:=PermissionJetRingRegisters.array _ (PermissionModulusLift.monic s) (NativeDfsLagrange.Original.real_degree s) (x.sample h).created.entry
  change PermissionCoordinateInput.xBlock x.1.w 1 (NativeDfsLagrange.Original.n0 s+1) a=PermissionCoordinateInput.xBlock x.1.w 1 (PermissionModulusSchedule.degree s) a
  rw [NativeDfsLagrange.Original.dim]

theorem Packet.source_file : Computes raw (LocalSum.source ∘ calculation):=by
  have get:Computes raw (birthFile ∘ birth):=(copy raw).computes.first
  have tkt:=get.first
  have s := tkt.then_ ((Ticket.parentField 3).computes.reindex (fun x:Packet=>x.1.ticket))
  have w := tkt.then_ ((Ticket.pointField 7).computes.reindex (fun x:Packet=>x.1.ticket))
  have n := tkt.then_ ((Ticket.parentField 0).computes.reindex (fun x:Packet=>x.1.ticket))
  have m := get.then_ (how_many.reindex birth)
  have factors:=plus (const raw 1) (plus n n)
  exact (copy raw).computes.both (s.both (w.both ((const raw 1).both (factors.both m))))

end Paper7.DenseChild
#print axioms Paper7.DenseChild.Address.acquire
#print axioms Paper7.DenseChild.Packet.source_file
