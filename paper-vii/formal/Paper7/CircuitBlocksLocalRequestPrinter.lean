import Paper7.CircuitBlocksLocalRequests

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def indices (N W G K:Term k):=layout (unitCount W G) W (start N W G K)
def ceiling_ (N W G K:Term k):=((indices N W G K).top.plus N).plus (.constant 1)
def window (N:Term k):=(Emit.succT N).plus (UniformTableau.Fixed.power (Emit.succT N) 6)
def relayPlan (N W G K B J:Term k):Plan k:=
  Emit.bindRank (indices N W G K).masks W W (requestPlan N.up W.up G.up K.up B.up J.up index)
def events (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool):List Relay.Event:=
  let q:=query O p j o Y;let B:=q.length+1
  request B (PackedReplay.code B 6 (knobs w g b (Code.width w g) j.val (hidden O p j))) (seed w q)

theorem relay_text (N W G K B J:Term k) (v:Fin k→ℕ) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool)
    (labels:b≤w+g) (wi:W.eval v=w) (gs:G.eval v=g) (bs:K.eval v=b) (bw:B.eval v=Code.width w g) (id_:J.eval v=j.val) (size:N.eval v=(query O p j o Y).length):
    let src:=memory (query O p j o Y);let m:=rows 0 src ((setup N W G K B J).rows v)
    text_ ((window N).eval v) m ((ceiling_ N W G K).eval v) (relayPlan N W G K B J) v=Relay.binary (events O p j o Y):=by
  let Q:=query O p j o Y;let old:=memory Q;let m:=rows 0 old ((setup N W G K B J).rows v);let r:=indices N W G K
  let cap:=(ceiling_ N W G K).eval v;let U:=(window N).eval v;let h:=hidden O p j;let e:=extend v h
  have sz:N.eval v=Q.length:=size
  have budget:U=Q.length+1+(Q.length+1)^6:=by
    change (N.eval v+1)+(UniformTableau.Fixed.power (Emit.succT N) 6).eval v=_
    rw [UniformTableau.Fixed.power_value];change N.eval v+1+(N.eval v+1)^6=_;rw [sz]
  have bfit:b≤2^Code.width w g:=by have:=Code.room w g;omega
  have fits:(sourceFile O p o).length≤N.eval v:=by rw [size,query,List.length_append];omega
  have original:=Emit.source_prefix (sourceFile O p o) (Code.field (Code.width w g) j.val++List.ofFn Y)
  obtain ⟨s,_keep⟩:=original_indices N W G K B J v old O p o j wi gs bs bw id_ bfit fits original
  have keep:agree Q.length m old:=by rw [←sz];exact _keep
  have raw:view m 0 (N.eval v)=Q:=(view_stable _ _ _ _ _ keep (by omega)).trans (by rw [sz];exact memory_view Q)
  have small:=small_parameters O p j o Y labels
  have width:w<Q.length+1:=small 0
  have max_:r.masks.eval v+(W.eval v+1)*(W.eval v+1)≤cap:=by
    change _≤(endRank r.masks W).eval v+N.eval v+1;rw [rank_end];omega
  have maxQ:N.eval v≤cap:=by change _≤r.top.eval v+N.eval v+1;omega
  have book:RankBoard m (r.masks.eval v) (W.eval v) (hiddenBit O p j):=by rw [wi];exact s.privRank
  let rest:=requestPlan N.up W.up G.up K.up B.up J.up (index:Term (k+1))
  have read_:=Emit.rank_bind r.masks W W rest v m cap U (hiddenBit O p j) le_rfl (by omega) max_ book
  rw [wi] at read_
  have cs:(fun i=>((digitsT W.up G.up K.up B.up J.up (index:Term (k+1))) i).eval e)=knobs w g b (Code.width w g) j.val h:=by
    funext i;fin_cases i
    · exact (Term.lifted ..).trans wi
    · exact (Term.lifted ..).trans gs
    · exact (Term.lifted ..).trans bs
    · exact (Term.lifted ..).trans bw
    · exact (Term.lifted ..).trans id_
    · exact index_value v h
  have base:(Emit.succT N.up).eval e=Q.length+1:=by change N.up.eval e+1=_;rw [Term.lifted,sz]
  have count_:(numberT N.up W.up G.up K.up B.up J.up index).eval e=PackedReplay.code (Q.length+1) 6 (knobs w g b (Code.width w g) j.val h):=by
    rw [numberT,PackedReplay.code_value,base,cs]
  have codeBound:=PackedReplay.code_bound (Q.length+1) (Nat.zero_lt_succ Q.length) 6 _ small
  change PackedReplay.code (Q.length+1) 6 (knobs w g b (Code.width w g) j.val h)<(Q.length+1)^6 at codeBound
  have nval:N.up.eval e=Q.length:=(Term.lifted ..).trans sz
  have wval:W.up.eval e=w:=(Term.lifted ..).trans wi
  have final_:=request_bytes N.up W.up G.up K.up B.up J.up index e m U cap Q (by rw [Term.lifted];omega) (by rw [Term.lifted];omega)
    (by rw [count_];omega) (by rwa [Term.lifted]) (by rwa [Term.lifted])
  change text_ U m cap (relayPlan N W G K B J) v=_
  apply read_.trans;change text_ U m cap rest e=_
  simpa only [nval,wval,count_,events] using final_

theorem request_printer:∃D:Decider,∃a:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D a f (fun n=>C*(n+1)^e) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool),b≤w+g→
      f (named w g b j.val (query O p j o Y))=Fields.word (Relay.binary (events O p j o Y)):=by
  let n:Term 6:=.var 0;let W:Term 6:=.var 1;let G:Term 6:=.var 2;let K:Term 6:=.var 3;let B:Term 6:=.var 4;let J:Term 6:=.var 5
  obtain ⟨D,a,f,C,e,steps,write⟩:=physical (by decide:6≤252) (setup n W G K B J) (relayPlan n W G K B J) (window n) (ceiling_ n W G K)
  refine ⟨D,a,f,C,e,steps,?_⟩;intro w g b O p j o Y labels
  let Q:=query O p j o Y;let v:=knobs Q.length w g b (Code.width w g) j.val
  have done_:=relay_text n W G K B J v O p j o Y labels rfl rfl rfl rfl rfl rfl
  have actual:=write v Q (show 0<n.eval v+1+(UniformTableau.Fixed.power (Emit.succT n) 6).eval v by omega)
  rw [←Fields.word_bits (f _)];exact congrArg Fields.word (actual.trans done_)

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.relay_text
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.request_printer

