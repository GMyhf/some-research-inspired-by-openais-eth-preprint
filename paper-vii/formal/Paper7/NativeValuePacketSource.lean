import Paper7.NativePhysicalCanonicalCoordinate
import Paper7.NativeDfsRawFileLift
import Paper7.NativeDfsCreationPrecision

/-! An addressed original packet has its actual immutable placement,
labels, edge settings and creation budget.  The same ordinary printer
constructs a canonical count for any requested jet/basis coordinate. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots NativePhysicalSlots.File NativeBinary
open ModeLabels SelectedRows NativePackets NativePacketPublicSource FinitePrecision
open Polynomial CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

structure Packet where
  f:TruncatedProbeMenu.Base[X]
  monic:f.Monic
  n:ℕ
  degree:f.natDegree=n+1
  p:ℕ
  ell:ℕ
  a:ℕ
  B:ℕ
  E:ℕ
  K:ℕ
  arg:NativeWords.Word (NativeOrder.Coeff f ell) p
  edges:Locations a B E
  Y:Fin E→Bool
  Xbits:Fin E→Bool
  tags:Pairs a B
  packet:Fin B
  axis:Fin a
  group:Fin 64
  address:Address (symbols tags axis) axis.val K
  point:FinitePrecision.Word (a+1)
  fits:2^a≤E+1
  active:Active axis.val point
  budget:weight (symbols tags axis) address<p

def Packet.raw (b:Packet) (q i:ℕ):Input:=
  graphSource b.f b.monic b.degree b.arg b.edges b.Y b.Xbits b.tags b.packet b.axis b.group b.address b.point q i
def Packet.dims (b:Packet) (q i:ℕ):Fin 13→ℕ:=
  sourceDims b.p b.ell b.n b.a b.B b.E b.axis b.K b.packet b.group b.point.val q i
def Packet.payload (b:Packet):Files.Word:=
  completeInput b.f b.monic b.degree b.arg b.edges b.Y b.Xbits b.tags b.axis b.address

def Packet.geom (b:Packet):=fromEdges b.edges
def Packet.s (b:Packet):=symbols b.tags b.axis
def Packet.tiles (b:Packet):=b.geom.tile b.s b.axis.val
def Packet.ports (b:Packet):=inputBits b.edges b.tags b.packet b.axis b.group b.Y b.Xbits
def Packet.entry (b:Packet):NativeWords.Word (NativeOrder.Coeff b.f b.ell) b.p:=
  SelectedPacket.entry b.tiles b.s b.axis.isLt b.point b.arg b.address b.packet b.group b.ports

def Packet.params (b:Packet) (q i:ℕ):Fin 19→ℕ:=
  NativePacketThreshold.values (actual b.geom b.s b.p b.ell b.n b.axis.val b.K b.point b.packet b.group) q i
def Packet.prefix_ (b:Packet):Files.Word:=
  publicFile b.f b.monic b.degree b.tiles b.s b.address b.packet b.group
    (b.geom.order b.s b.axis.val b.packet b.group) b.ports b.arg b.p.size 5
def Packet.query (b:Packet) (C e q i:ℕ):Input:=
  NativeBoolean.BinaryCode.query (NativeFamilyClosedQuery.closed NativePacketPublicSource.family privateT flagT
    C e (b.params q i) b.prefix_)
def Packet.coord (b:Packet) (q:Fin b.ell) (i:Fin (b.n+1)):FinitePrecision.Word b.p:=
  NativeCount.coordinate (NativeOrder.twoBasis b.monic (by rw [b.degree];omega) b.ell) b.p ((finCongr b.degree).symm i,q) b.entry

theorem count_compiled {α:Type} (C e:ℕ) (b:α→Packet) (q i:α→ℕ):
    Prints (fun a=>Fields.bits ((b a).raw (q a) (i a))) (fun a=>Fields.bits ((b a).query C e (q a) (i a))):=by
  obtain ⟨D,o,F,A,d,time,compile⟩:=graph_printed
  let pre:=fun a=>NativeBoolean.ParameterStream.binarySource (by decide:19≤123) ((b a).params (q a) (i a)) (b a).prefix_
  have first:Prints (fun a=>Fields.bits ((b a).raw (q a) (i a))) (fun a=>Fields.bits (pre a)):=by
    apply from_raw _ _ time
    intro a
    let z:=b a
    exact compile z.f z.monic z.degree z.arg z.edges z.Y z.Xbits z.tags z.packet z.axis z.group z.address
      z.point (q a) (i a) z.fits
  obtain ⟨R,r,G,B,d',clock,assembled⟩:=NativeFamilyClosedQuery.binary_printed NativePacketPublicSource.family
    (by decide:19≤123) privateT flagT C e
  apply first.then_ (from_raw pre _ clock _)
  intro a;exact assembled ((b a).params (q a) (i a)) (b a).prefix_

theorem correct_query (O:Input→ℕ) (standard:CountCompiler.IsCount O):
    ∃C e,∀(b:Packet) (q:Fin b.ell) (i:Fin (b.n+1)),
      (O (b.query C e q.val i.val):FinitePrecision.Word b.p)=b.coord q i:=by
  obtain ⟨C,e,correct⟩:=canonical_coordinates O standard
  refine ⟨C,e,?_⟩;intro b q i
  exact correct b.f b.monic b.degree b.tiles b.s (b.geom.printed b.s b.axis.val) b.axis.isLt b.point b.active
    b.address b.packet b.group (b.geom.order b.s b.axis.val b.packet b.group) b.ports b.arg b.p.size 5
    (field_bound b.s b.address b.p b.budget b.packet) (by decide) q i

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.count_compiled
#print axioms Paper7.NativeValueOracle.correct_query
