import Paper7.NativeDfsPacketGraphFile
import Paper7.BackdoorPhysicalOrdinaryReturn
/-! The complete frozen-packet result is a standard two-track reply
at the same clock and peak space, suitable for fixed-origin calls. -/
noncomputable section
namespace Paper7.NativeDfsPacket.Graph
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Packing NativeGraphLabels NativeGraphMeasure NativeGraphQuery
open NativeBinary ModeLabels SelectedRows NativePackets NativePacketPublicSource FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionJetRingRegisters
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Polynomial QuadraticVerifier.BackdoorCount
open scoped Polynomial

theorem binary:∃Z:Decider,∃o:Fin Z.k,∃C e₀:ℕ,∀(scale delta depth:ℕ),0<delta → 6≤(scale/delta).log2 →
    let a:=NativePrinted.exponent (scale/delta).log2 depth
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    {w ell E V B K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (p:Fin (packets (graphTag x y a))) (d:Fin a) (g:Fin 64) (β:Address (symbols (labels (graphTag x y a)) d) d.val K)
    (t:Word (a+1)),NativePrinted.leafThreshold scale (scale/delta).log2<E →
    (∀j,Fintype.card {i:Fin E//x i=j}≤Packing.degree scale delta) →
    (∀j,Fintype.card {i:Fin E//y i=j}≤Packing.degree scale delta) →
    Active d.val t → weight (symbols (labels (graphTag x y a)) d) β<w →
    let tag:=graphTag x y a;let e:=placement tag;let labs:=labels tag;let P:=fromEdges e;let s:=symbols labs d
    let L:=P.tile s d.val;let u:=inputBits e labs p d g Y X
    let input:=NativeGraphQuery.original f hm deg arg x y Y X p d g β t 0 0
    let cost:=C*(input.1+1)^e₀;let count:=2^(L.rows p g*PacketCount.bits d.val K)
    let bytes:=PermissionCoordinateInput.xBlock w ell (n+1) (array f hm deg (NativeWordJet.equiv (AdjoinRoot f) w ell (SelectedPacket.entry L s d.isLt t arg β p g u)))
    ∃time,time≤(count+1)*cost ∧ NativeDfsControl.FileCall.Returns Z o input (Fields.word bytes) time cost:=by
  obtain ⟨D,d,C,e,run_⟩:=original
  let E:=NativeDfsReplayExport.engine direct shape.acc shape.cell
  refine ⟨LeafPorts.binary E D d,LeafPorts.output E D d,C,e,?_⟩
  intro s δ h pos large a f hm n deg w ell edges V B K x l r Y X p d₀ g β t active left right keep wt
  obtain ⟨u,hu,done_⟩:=run_ s δ h pos large f hm deg x l r Y X p d₀ g β t active left right keep wt
  exact ⟨u,hu,LeafPorts.converted E D d _ _ _ _ done_⟩
end Paper7.NativeDfsPacket.Graph
#print axioms Paper7.NativeDfsPacket.Graph.binary
