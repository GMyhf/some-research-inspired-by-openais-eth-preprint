import Paper7.NativeDfsPacketGraphSource
import Paper7.NativeDfsPacketNamed

/-! A frozen packet is read and evaluated at its own creation site.
Only its bare ordered endpoints, the two observed port-bit lists,
its original numeric fields, argument/modulus, and address enter the
physical source. Every coordinate is written during this single call. -/
noncomputable section
namespace Paper7.NativeDfsPacket.Graph
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Packing NativeGraphLabels NativeGraphMeasure NativeGraphQuery
open NativeBinary ModeLabels SelectedRows NativePackets NativePacketPublicSource FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionJetRingRegisters
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Polynomial
open scoped Polynomial

theorem original:∃Z:Decider,∃o:Fin Z.k,∃C e₀:ℕ,∀(scale delta depth:ℕ),0<delta → 6≤(scale/delta).log2 →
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
    ∃time,time≤(count+1)*cost ∧ NativeDfsReplayExport.Saved direct shape.acc shape.cell Z o input time cost bytes:=by
  obtain ⟨D,o,F,J,h,prep,fields⟩:=source_file
  obtain ⟨Z,b,C,e₀,exec⟩:=named D o F J h prep
  refine ⟨Z,b,C,e₀,?_⟩;intro scale delta depth hδ large a f hm n deg w ell E V B K arg x y Y X p d g β t act dl dr keep weight_
  let tag:=graphTag x y a;let e:=placement tag;let labs:=labels tag;let P:=fromEdges e;let sym:=symbols labs d
  let L:=P.tile sym d.val;let u:=inputBits e labs p d g Y X;let raw:=NativeGraphQuery.original f hm deg arg x y Y X p d g β t 0 0
  obtain ⟨_,size_,_,_,_⟩:=packed x y scale delta depth hδ large act dl dr
  have density:packets tag≤3*E:=(Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans size_
  have grid:=active_grid scale delta depth E (by omega) act
  have w_:W a≤E+1:=by
    have hold:W a≤64^(2*a):=Nat.pow_le_pow_right (by decide:0<64) (by omega)
    exact (hold.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans grid.2.1)).trans (Nat.le_succ _)
  have src:=fields f hm deg arg x y Y X p d g β t w_ density (grid.2.2.trans (Nat.le_succ _))
  exact exec f hm deg L sym (P.printed sym d.val) d.isLt t keep β p g (P.order sym d.val p g) u arg w.size 5 raw
    (field_bound sym β w weight_ p) (by decide) src

end Paper7.NativeDfsPacket.Graph
#print axioms Paper7.NativeDfsPacket.Graph.original
