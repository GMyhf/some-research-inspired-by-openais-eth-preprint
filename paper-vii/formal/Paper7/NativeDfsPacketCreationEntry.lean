import Paper7.NativeDfsPacketRequestFields
import Paper7.NativeDfsPacketSeatMeaning
import Paper7.NativeDfsPacketOrdinaryFile
import Paper7.NativeDfsPrintedCharge
/-! A single stored creation site contains its own nominal precision,
algebra argument and screened address. The only subsequent input
is the real packet identifier and its compressed edge assignment. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeGraphQuery Scan
open NativeDfsControl NativeDfsControl.Files NativePackets ModeLabels SelectedRows FinitePrecision
open PermissionJetRingRegisters Polynomial CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

structure ActiveSite where
  scale:ℕ
  delta:ℕ
  depth:ℕ
  pos:0<delta
  large:6≤(scale/delta).log2
  E:ℕ
  V:ℕ
  H:ℕ
  x:Fin E→Fin V
  y:Fin E→Fin H
  Y:Fin E→Bool
  X:Fin E→Bool
  active:NativePrinted.leafThreshold scale (scale/delta).log2<E
  left:∀v,Fintype.card {e:Fin E//x e=v}≤Packing.degree scale delta
  right:∀v,Fintype.card {e:Fin E//y e=v}≤Packing.degree scale delta

abbrev ActiveSite.a (s:ActiveSite):ℕ:=NativePrinted.exponent (s.scale/s.delta).log2 s.depth
abbrev ActiveSite.tag (s:ActiveSite):=graphTag s.x s.y s.a

theorem ActiveSite.word_bound (s:ActiveSite):W s.a≤s.E+1:=by
  have grid:=active_grid s.scale s.delta s.depth s.E (show 0<(s.scale/s.delta).log2 by have:=s.large;omega) s.active
  have wide:W s.a≤64^(2*s.a):=Nat.pow_le_pow_right (by decide:0<64) (by omega)
  exact (wide.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s.a)).trans grid.2.1)).trans (Nat.le_succ _)

structure Created where
  site:ActiveSite
  f:TruncatedProbeMenu.Base[X]
  hm:f.Monic
  n:ℕ
  deg:f.natDegree=n+1
  w:ℕ
  ell:ℕ
  K:ℕ
  arg:NativeWords.Word (NativeOrder.Coeff f ell) w
  p:Fin (packets site.tag)
  d:Fin site.a
  g:Fin 64
  beta:Address (symbols (labels site.tag) d) d.val K
  t:FinitePrecision.Word (site.a+1)
  keep:Active d.val t
  usable:weight (symbols (labels site.tag) d) beta<w
  B:ℕ
  name:p.val≤B
  spins:Fin (edges site.x site.y d g)→Bool

def Created.req (c:Created):Request:=
  let s:=c.site
  ⟨s.E,s.V,s.H,s.a,c.w,c.ell,c.n,c.K,c.t.val,s.x,s.y,s.Y,s.X,c.d,c.g,c.p,c.B,c.name,s.word_bound,
   NativePacketPublicSource.payloadFile c.f c.hm c.deg c.arg++addressFile (labels s.tag) c.d c.beta c.w.size,c.spins⟩

def Created.entry (c:Created):AlgebraWord c.f c.w c.ell:=
  NativeWordJet.equiv (AdjoinRoot c.f) c.w c.ell
    (SelectedPacket.entry c.req.tile c.req.symbols c.d.isLt c.t c.arg c.beta c.p c.g c.req.actual)

def Created.result (c:Created):List Bool:=PermissionCoordinateInput.xBlock c.w c.ell (c.n+1) (array c.f c.hm c.deg c.entry)
def Created.count (c:Created):ℕ:=2^(c.req.tile.rows c.p c.g*PacketCount.bits c.d.val c.K)

def Created.input (c:Created):Input:=
  NativeGraphQuery.original c.f c.hm c.deg c.arg c.site.x c.site.y c.req.Y c.req.X c.p c.d c.g c.beta c.t 0 0

theorem input_exact (c:Created):c.input=c.req.out:=rfl

attribute [local irreducible] NativeGraphQuery.original inputBits graphTag packets NativePhysicalSlots.Packing.placement fromEdges SelectedPacket.entry
attribute [local irreducible] PermissionCoordinateInput.xBlock array

theorem original_packet:∃M:Decider,∃m:Fin M.k,∃J h:ℕ,∀c:Created,
    let cost:=J*(c.input.1+1)^h
    ∃t≤(c.count+1)*cost,FileCall.Returns M m c.input (Fields.word c.result) t cost:=by
  obtain ⟨M,m,J,h,run_⟩:=NativeDfsPacket.Graph.binary
  exact ⟨M,m,J,h,fun c=>run_ c.site.scale c.site.delta c.site.depth c.site.pos c.site.large c.f c.hm c.deg c.arg c.site.x c.site.y c.req.Y c.req.X c.p c.d c.g c.beta c.t c.site.active c.site.left c.site.right c.keep c.usable⟩

attribute [local irreducible] Created.count Created.result Created.req Request.source Request.out Created.input

theorem created_file:∃D:Decider,∃d:Fin D.k,∃C e:ℕ,∀c:Created,
    let src:=c.req.source;let fee:=C*(src.length+1)^e
    ∃u≤(c.count+1)*fee,FileCall.Returns D d (Fields.word src) (Fields.word c.result) u fee:=by
  obtain ⟨M,m,J,h,computed⟩:=original_packet
  let a:=fun c:Created=>c.req.source;let b:=fun c:Created=>Fields.bits c.input
  have prepare:Prints a b:=(full.reindex Created.req).congr (fun c=>congrArg Fields.bits (input_exact c).symm)
  apply after_search (src:=a) (req:=b) (out:=Created.result) prepare Created.count M m J h
  intro c;obtain ⟨u,hu,done_⟩:=computed c
  have len:(b c).length=c.input.1:=List.length_ofFn
  rw [len];refine ⟨u,hu,?_⟩;change FileCall.Returns M m (Fields.word (Fields.bits c.input)) _ u _;rw [Fields.word_bits];exact done_
end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.created_file
