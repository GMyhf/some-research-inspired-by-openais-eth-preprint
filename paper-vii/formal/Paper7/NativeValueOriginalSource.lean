import Paper7.NativeValueCreatedCoordinate
import Paper7.NativeDfsPostedCreation
import Paper7.NativeGraphOriginalCoordinate
import Paper7.NativeValueOraclePrepare

/-! The domain here is the original immutable DFS creation site.
Physical parsing obtains the parent incidences, the assignment on
its actual compressed ports and the graph-only conditional layout. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File
open NativeGraphLabels NativeGraphTrial NativeGraphQuery
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages

set_option maxHeartbeats 1000000
attribute [local irreducible] Prints

abbrev Born:=NativeDfsNetwork.PacketPorts.Created

def placed (c:Born):Packet where
  f:=c.f
  monic:=c.hm
  n:=c.n
  degree:=c.deg
  p:=c.w
  ell:=c.ell
  a:=c.site.a
  B:=packets c.site.tag
  E:=c.site.E
  K:=c.K
  arg:=c.arg
  edges:=placement c.site.tag
  Y:=c.req.Y
  Xbits:=c.req.X
  tags:=labels c.site.tag
  packet:=c.p
  axis:=c.d
  group:=c.g
  address:=c.beta
  point:=c.t
  fits:=by
    let s:=c.site
    have lg:0<(s.scale/s.delta).log2:=by have:=s.large;omega
    exact ((active_grid s.scale s.delta s.depth s.E lg s.active).2.2).trans (Nat.le_succ _)
  active:=c.keep
  budget:=c.usable

theorem bare_layout:Prints (fun c:Born=>Fields.bits c.input) (fun c=>Fields.bits ((placed c).raw 0 0)):=by
  obtain ⟨D,o,F,A,e,clock,render⟩:=physical_source
  apply from_raw _ _ clock
  intro c
  let s:=c.site
  have hit:packets s.tag*2^s.a≤3*s.E:=
    (packed s.x s.y s.scale s.delta s.depth s.pos s.large s.active s.left s.right).2.1
  exact render c.f c.hm c.deg c.arg s.x s.y c.req.Y c.req.X c.p c.d c.g c.beta c.t 0 0 s.word_bound
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s.a)).trans hit)

theorem placed_entry (c:Born):
    NativeWordJet.equiv (AdjoinRoot c.f) c.w c.ell (placed c).entry=c.entry:=rfl

attribute [local irreducible] Created.req Created.input NativeDfsNetwork.PacketPorts.Request.source
  NativeDfsNetwork.PacketPorts.Request.out NativeGraphQuery.original Packet.raw placed

theorem creation_data:Prints (fun c:Born=>c.req.source) (fun c=>Fields.bits ((placed c).raw 0 0)):=by
  have prepare:Prints (fun c:Born=>c.req.source) (fun c=>Fields.bits c.input):=
    (full.reindex (fun c:Born=>c.req)).congr (fun c=>congrArg Fields.bits (input_exact c).symm)
  exact prepare.then_ bare_layout

structure Later where
  c:Born
  w:ℕ
  le_:c.w≤w

def Later.request (a:Later):Request:=⟨placed a.c,a.w,by simpa only [placed] using a.le_⟩
def Later.source (a:Later):Files.Word:=pair (tally a.w) a.c.req.source

theorem lifted_file:Prints Later.source (fun a=>a.request.source 0 0):=by
  have raw:Prints Later.source (fun a=>a.c.req.source):=(copy Later.source).second
  have wid:Prints Later.source (fun a=>tally a.w):=(copy Later.source).first
  change Prints Later.source (fun a=>pair (tally a.w) (Fields.bits ((placed a.c).raw 0 0)))
  exact wid.both (raw.then_ (creation_data.reindex Later.c))

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.creation_data
#print axioms Paper7.NativeValueOracle.lifted_file
