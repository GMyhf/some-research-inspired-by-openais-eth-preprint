import Paper7.CircuitBlocksLocalQueryName
import Paper7.QuadraticVerifierPhysicalRelayChained
import Paper7.WordMultiTapeUniformTableau

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def request (B c:ℕ) (xs:List Bool):List Relay.Event:=
  List.replicate B .dimension++(List.replicate c .rank++xs.map .data)

theorem requested (B c:ℕ) (xs:List Bool):
    Relay.Loader.requested (request B c xs)=PackedReplay.pairValues B c ∧ Relay.payload (request B c xs)=xs:=by
  obtain ⟨dim,rank_,data_⟩:=Relay.data_only xs
  simp only [Relay.inputs,Relay.rank,Relay.payload] at dim rank_ data_
  have dims:Relay.inputs (request B c xs)=B:=by simp [Relay.inputs,request,List.count_append,dim];apply List.count_eq_zero.mpr;simp
  have rank:Relay.rank (request B c xs)=c:=by simp [Relay.rank,request,List.count_append,rank_];apply List.count_eq_zero.mpr;simp
  constructor
  · funext i;fin_cases i
    · exact dims
    · exact rank
  · simp [Relay.payload,request,List.filterMap_append,data_]

def tag (z:Term k) (e:Relay.Event):Plan k:=expand (fun _=>Relay.bits e) (many z false)
theorem tag_ (z:Term k) (e:Relay.Event) (U:ℕ) (m:ℤ→Bool) (cap:ℕ) (v:Fin k→ℕ) (small:z.eval v≤U):
    text_ U m cap (tag z e) v=Relay.binary (List.replicate (z.eval v) e):=by
  rw [tag,expanded,many_ _ _ _ _ _ _ small]
  have h:=replicated (List.replicate (z.eval v) false) e Relay.bits
  simpa only [List.length_replicate,Relay.binary] using h

def seedPlan (N W:Term k):Plan k:=
  let L:=Emit.succT W
  .seq (literal [false]) (.seq (many L true) (.seq (literal [false]) (.seq (many L false) (interval (.constant 0) N))))
theorem seed_bytes (N W:Term k) (U:ℕ) (m:ℤ→Bool) (cap:ℕ) (v:Fin k→ℕ) (xs:List Bool)
    (small:N.eval v≤U) (wide:W.eval v+1≤U) (room:N.eval v≤cap) (data_:view m 0 (N.eval v)=xs):
    text_ U m cap (seedPlan N W) v=seed (W.eval v) xs:=by
  have field_:=interval_ (.constant 0) N U v m cap small (by change 0+N.eval v≤cap;omega)
  change text_ U m cap (interval (.constant 0) N) v=view m 0 (N.eval v) at field_
  rw [seedPlan,text_,text_,text_,text_,literal_,many_ _ _ _ _ _ _ wide,many_ _ _ _ _ _ _ wide,field_,data_]
  simp [seed,preamble,Fields.unary,List.append_assoc,Emit.succT,Term.plus,Term.eval,Bin.eval]

def digitsT (W G K B J H:Term k):Fin 6→Term k:=![W,G,K,B,J,H]
def numberT (N W G K B J H:Term k):Term k:=PackedReplay.codeTerm (Emit.succT N) 6 (digitsT W G K B J H)
def requestPlan (N W G K B J H:Term k):Plan k:=.seq (tag (Emit.succT N) .dimension) (.seq (tag (numberT N W G K B J H) .rank)
  (expand (fun bit=>Relay.bits (.data bit)) (seedPlan N W)))

theorem request_bytes (N W G K B J H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U cap:ℕ) (Q:List Bool)
    (small:N.eval v+1≤U) (wide:W.eval v+1≤U) (bounded:(numberT N W G K B J H).eval v≤U)
    (space:N.eval v≤cap) (raw:view m 0 (N.eval v)=Q):
    let c:=(numberT N W G K B J H).eval v
    text_ U m cap (requestPlan N W G K B J H) v=Relay.binary (request (N.eval v+1) c (seed (W.eval v) Q)):=by
  have first_:=tag_ (Emit.succT N) .dimension U m cap v small
  have second_:=tag_ (numberT N W G K B J H) .rank U m cap v bounded
  rw [requestPlan,text_,text_,first_,second_,expanded,seed_bytes _ _ _ _ _ _ _ (by omega) wide space raw]
  simp only [Relay.binary,request,List.flatMap_append,List.flatMap_map];rfl

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.requested
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.request_bytes

