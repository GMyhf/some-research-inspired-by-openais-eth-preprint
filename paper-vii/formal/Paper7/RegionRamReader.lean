import Paper7.RegionRamStreamCost
import Paper7.RegionRamReplay
import Paper7.RegionRamInstall
import Paper7.RegionDemandDynamicMachine
/-! A fixed ordinary formatter for the read instruction. Its externally
visible result is obtained from the actual bit RAM. Its time pays for
the complete formatter run and all emitted addresses. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.RamEngine
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames
open Ram (readWire instructions transfers keys stream)

structure Reader (load:ℕ) where
  device:Routine
  A:ℕ
  e:ℕ
  format:∀q:Demand.Query,let src:=enter load q.file;let P:=A*(src.length+1)^e;let wire:=stream (keys q)
    ∃t,t+transfers wire≤P ∧ device.takes src wire t P

def Reader.fee {load:ℕ} (r:Reader load) (src:Word):ℕ:=r.A*(src.length+1)^r.e

theorem reader (load:ℕ):Nonempty (Reader load):=by
  let src:=fun q:Demand.Query=>enter load q.file
  have noBit:Prints src (fun q=>save load q.file):=dropOne (fun _:Demand.Query=>false) _
  have strip:Prints src Demand.Query.file:=noBit.then_ (unaryTail (fun _:Demand.Query=>load) Demand.Query.file)
  have exec:=strip.computes.then_ Ram.print_keys
  obtain ⟨D,o,B,b,run_⟩:=exec
  have poly:PolyBound (fun n=>B*(n+1)^b+4*(n+B*(n+1)^b)+1):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  refine ⟨⟨⟨D,o⟩,A,e,?_⟩⟩;intro q
  let x:=src q;let w:=stream (keys q);let P:=B*(x.length+1)^b
  obtain ⟨t,ht,act⟩:=run_ q
  have length:w.length≤x.length+t:=returned_length act
  have cap:P+4*(x.length+P)+1≤A*(x.length+1)^e:=pay x.length
  change t≤P at ht
  refine ⟨t,?_,space_mono act (show P≤A*(x.length+1)^e by omega)⟩
  rw [Ram.transfer_cost];change t+ (4*w.length+1)≤A*(x.length+1)^e;omega

def Genuine {load:ℕ} (r:Reader load) (m:Tables.Memory) (cells:ℕ) (src ans:Word):Prop:=
  ∃wire t,r.device.takes src wire t (r.fee src) ∧ t+transfers wire≤r.fee src ∧
    readWire m wire=ans ∧ ∀k∈instructions wire,2^k.length≤cells

def Reader.port {load:ℕ} (r:Reader load) (m:Tables.Memory) (cells:ℕ):RamFrames.Port:=
  ⟨Genuine r m cells,fun x _=>r.fee x,fun x _=>r.fee x⟩

theorem ready_read {load:ℕ} (r:Reader load) (m:Tables.Memory) (q:Demand.Query) (f:q.x.Values)
    (prior:Ram.Slot m q.x.limit q.v q.pins (f q.v (Source.number q.pins)).file):
    Genuine r m (Ram.cells q.x) (enter load q.file) (f q.v (Source.number q.pins)).file:=by
  obtain ⟨t,ht,form⟩:=r.format q
  refine ⟨stream (keys q),t,form,ht,?_,?_⟩
  · rw [Ram.read_wire,←Ram.bit_count q f];exact Ram.read_correct _ _ _ _ _ prior
  · intro k mem;rw [instructions,Ram.decoded _ _ (Ram.stream_length _)] at mem;exact Ram.region_cells q k mem

structure Reference (D:Decider) (d:Fin D.k) where
  op:Routine
  correct:∀(q:Demand.Query) (f:q.x.Values) (M J W:ℕ) (T:ℕ→ℕ),q.x.Ground f D d M J W T→
    ∃t w,op.takes q.file (f q.v (Source.number q.pins)).file t w

theorem reference (D:Decider) (d:Fin D.k):Nonempty (Reference D d):=by
  obtain ⟨R,_,_,_,_,_,run_⟩:=Dynamic.ordinary D d
  refine ⟨⟨R,?_⟩⟩;intro q f M J W T gr;obtain ⟨t,_,ret⟩:=run_ q f M J W T gr;exact ⟨t,_,ret⟩

def Truth {D:Decider} {d:Fin D.k} (z:Reference D d) (load:ℕ) (src ans:Word):Prop:=
  ∃q:Word,src=enter load q ∧ ∃t W,z.op.takes q ans t W

def Reference.port {D:Decider} {d:Fin D.k} (z:Reference D d) {load:ℕ} (r:Reader load):RamFrames.Port:=
  ⟨Truth z load,fun x _=>r.fee x,fun x _=>r.fee x⟩

theorem truthful {D:Decider} {d:Fin D.k} (z:Reference D d) {load:ℕ} (r:Reader load):
    RamFrames.Unambiguous (z.port r):=by
  rintro src a b ⟨q,h,t,W,left⟩ ⟨q',h',u,V,right⟩
  have same:q=q':=List.append_cancel_left ((List.cons.inj (h.symm.trans h')).2)
  subst q';exact RamFrames.output_unique left right

def joint {D:Decider} {d:Fin D.k} (z:Reference D d) {load:ℕ} (r:Reader load) (m:Tables.Memory) (cells:ℕ):RamFrames.Port:=
  ⟨fun x y=>Truth z load x y ∧ Genuine r m cells x y,fun x _=>r.fee x,fun x _=>r.fee x⟩

theorem restrict {D:Decider} {d:Fin D.k} (z:Reference D d) {load:ℕ} (r:Reader load) (m:Tables.Memory) (cells:ℕ):
    RamFrames.Restriction (joint z r m cells) (z.port r):=⟨fun _ _ h=>h.1,rfl,rfl⟩

end Paper7.RegionHierarchy.Deployment.Demand.RamEngine
#print axioms Paper7.RegionHierarchy.Deployment.Demand.RamEngine.reader
#print axioms Paper7.RegionHierarchy.Deployment.Demand.RamEngine.ready_read
