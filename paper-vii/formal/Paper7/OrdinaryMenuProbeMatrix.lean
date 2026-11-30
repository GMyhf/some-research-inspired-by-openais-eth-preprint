import Paper7.NativeValueProbeRowOutput

/-! Complete public Cauchy row on any specified physical packing.
The file contains the row slot, all original column slots and the guessed
column spins. A single ordinary program regenerates the public field and
probe argument, evaluates the true row and emits every basis coordinate. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf.RingFiles NativeBinary
open NativeDfsLagrange.Original PermissionJetRingRegisters PermissionModulusSchedule NativePackets NativeNetwork
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeValueOracle
open scoped BigOperators
attribute [local irreducible] Prints PermissionModulusLift.lifted
structure Row where
  field:Probe.Data
  a:ℕ
  B:ℕ
  G:Layout a B
  t:FinitePrecision.Word (a+1)
  p:Fin B
  i:Fin (G.rows p)
  x:Fin (G.cols p)→Bool
namespace Row
def counts (r:Row):Fin 7→ℕ:=![r.field.w,r.field.ell,r.field.n,r.a,2^r.a,r.t.val,r.G.cols r.p]
def tags (r:Row):Files.Word:=NativeMatrixRow.sourceFile r.a (r.G.rowSlot r.p r.i).val (fun j=>(r.G.colSlot r.p j).val) r.x []
def contents (r:Row):Files.Word:=NativeMatrixRow.sourceFile r.a (r.G.rowSlot r.p r.i).val (fun j=>(r.G.colSlot r.p j).val) r.x r.field.payload
def source (r:Row):Files.Word:=pair (tuple (counts r)) (pair (tags r) r.field.source)
def weight (r:Row):Element r.field.s r.field.w r.field.ell:=form r.G (weights r.G r.t r.field.node) r.p r.x r.i

theorem data:Prints source contents:=by
  let p:=copy source
  apply (p.second.first.append (p.second.second.then_ (Probe.payload.reindex Row.field))).congr
  intro r;simp [tags,contents,NativeMatrixRow.sourceFile,List.append_assoc]
theorem header (j:Fin 7):Prints source (fun r=>tally (r.counts j)):=
  (copy source).first.then_ (tuple_field counts j)
theorem actual:Prints source (fun r=>block r.field.s r.field.w r.field.ell r.weight):=by
  have raw:=frame source (by decide:7≤252) counts contents header data
  obtain ⟨D,o,F,A,e,clk,solve⟩:=PermissionExposedSliceFile.ordinary NativeMatrixRow.machineFamily (by decide:7≤252) ProbeRow.start ProbeRow.countT
  apply raw.raw clk;intro r;apply (solve r.counts r.contents).trans
  rw [ProbeRow.base_value,ProbeRow.size_value]
  let z:=r.field
  let addr:=NativeMatrixRow.accumulator z.w z.ell z.n r.a (r.G.cols r.p)
  have v:=NativeMatrixRow.source_output z.f z.hm z.deg r.G r.t r.p r.i id r.x z.node
  dsimp only at v
  have same:z.payload=PermissionJetInverseSource.file z.ell (array z.f z.hm z.deg z.node) z.coeffs:=by
    unfold Probe.Data.payload NativePacketPublicSource.payloadFile Probe.Data.arg
    rw [RingEquiv.apply_symm_apply];rfl
  have state:rep z.f z.hm z.deg (Interpreter.rows 0 (memory r.contents) (NativeMatrixRow.machineFamily.rows r.counts)) addr r.weight:=by
    change rep _ _ _ (Interpreter.rows 0 (memory (NativeMatrixRow.sourceFile _ _ _ r.x z.payload)) _) _ _
    rw [same];exact v
  apply (NativeJetArrayFile.represented z.f z.hm z.deg _ _ r.weight state).trans
  change PermissionCoordinateInput.xBlock _ _ (n0 z.s+1) _=PermissionCoordinateInput.xBlock _ _ (degree z.s) _
  rw [dim];rfl
end Row
end Paper7.OrdinaryMenuProbe
#print axioms Paper7.OrdinaryMenuProbe.Row.actual
