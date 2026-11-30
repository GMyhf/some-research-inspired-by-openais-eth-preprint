import Paper7.CircuitBlocksNoInterfaceReplay
import Paper7.CircuitBlocksLocalOriginal

namespace Paper7.CircuitBlocks.Boundary.NoInterface
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages BlockEntry
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def SourceAnswer (D:Decider) (a:Fin D.k) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (t width:ℕ):Prop:=
  let xs:=Emit.bare O p o;let L:=w+1;let n:=Nat.card {x:Fin w→Bool // p.run (Gate.value x) o=true}
  Relay.Loader.Answer (Relay.Chain.machine wideEngine D.machine a) (Relay.Chain.boot wideEngine a (D.initial (Fields.word xs)))
    (Relay.Chain.output wideEngine D.k) 0 t width 1 (L+1+L) (Walsh.Exported.word (BitStream.low L n []))

theorem bare_engine:∃D:Decider,∃a:Fin D.k,∃C d:ℕ,∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g),
    b≤w+g→interfaces O p=0→let j:=O.gate o;let W:=C*((bareQuery O p j o (fun _=>false)).length+1)^d
    ∃t,t≤2^hidden O p j*W ∧ SourceAnswer D a O p o t W:=by
  obtain ⟨reader,r,owner,C0,d0,raw,claimed⟩:=original_owner
  obtain ⟨next,k,load_,C1,d1,build,bytes⟩:=original_printer
  obtain ⟨A,i,prepare⟩:=PermissionExposedPairFilter.compose_poly raw build
  let D:=call reader r next;let a:=slot r k
  obtain ⟨K,e,core⟩:=scaled_replay
  obtain ⟨C,d,power⟩:=(allFees A i K e).polynomial
  refine ⟨D,a,C,d,?_⟩;intro w g b O p o labels zero
  let j:=O.gate o;let Y:=fun _:Fin (arity O p j)=>false
  let Q:=query O p j o Y;let B:=Q.length+1;let L:=w+1;let h:=hidden O p j
  let N:=(bareQuery O p j o Y).length;let x:=Fields.word (Emit.bare O p o);let es:=events O p j o Y
  let s:=K*B^e;let v:=knobs w g b (Code.width w g) j.val h;let c:=PackedReplay.code B 6 v
  let num:=Nat.card {xx:Fin w→Bool // p.run (Gate.value xx) o=true}
  let ans:=Walsh.Exported.word (BitStream.low L num [])
  obtain ⟨p0,maxT,stop,at0,bits⟩:=prepare x
  have content:(load_∘owner) x=Fields.word (Relay.binary es):=by
    rw [Function.comp_apply,claimed O p o labels zero];exact bytes O p j o Y labels
  have file:∀z l,(run D.machine (D.initial x) p0).tape a z l=Relativized.RawWriter.sourceCell (Fields.word (Relay.binary es)) z l:=by
    intro z l;exact (bits z l).trans (congrArg (fun I=>Relativized.RawWriter.sourceCell I z l) content)
  obtain ⟨u,time,body⟩:=core O p j o Y labels
  obtain ⟨inputs,data_⟩:=requested B c (seed w Q)
  have amt:num=2^(w-h)*tally O p j o Y (2^h):=by
    have known:=output_only O p zero o Y
    have actual:amount O p j o Y=tally O p j o Y (2^h):=(congrArg Int.toNat (entry_count O p j o Y)).symm
    exact known.trans (congrArg (fun x=>2^(w-h)*x) actual)
  have counted:Walsh.Stream.CountRun wideEngine (Relay.Loader.requested es) (memory (Relay.payload es)) u s 1 (L+1+L) ans:=by
    change Walsh.Stream.CountRun wideEngine (Relay.Loader.requested (request B c (seed w Q))) (memory (Relay.payload (request B c (seed w Q)))) _ _ _ _ _
    rw [inputs,data_];unfold ans;rw [amt];exact body
  obtain ⟨t,joined,result⟩:=Relay.Chain.physical wideEngine D.machine (D.initial x) a es p0 u s 1 (L+1+L) ans (fun _=>rfl) stop at0 file counted
  have qle:Q.length≤N:=by change _≤(Fields.unary b++Q).length;rw [List.length_append];omega
  have src:x.1≤N:=by
    change (Fields.unary b++sourceFile O p o).length≤(Fields.unary b++(sourceFile O p o++(Code.field (Code.width w g) j.val++List.ofFn Y))).length
    simp only [List.length_append];omega
  have pre:p0≤A*(N+1)^i:=maxT.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) i))
  have relay:Relay.Loader.cost es≤64*(N+1)^6:=(relay_fee O p j o Y labels).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : Q.length+1≤N+1) 6))
  have ram:s≤K*(N+1)^e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [B];omega) e)
  obtain ⟨budget,space⟩:=combined A i K e N (2^h) p0 (Relay.Loader.cost es) u t s (pow_pos (by decide) _) pre relay ram time joined
  exact ⟨t,budget.trans (Nat.mul_le_mul_left _ (power N)),Relay.wider _ _ _ _ _ _ _ _ _ _ (space.trans (power N)) result⟩

theorem original_zero_interface:∃D:Decider,∃a:Fin D.k,∃C d:ℕ,∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g),
    b≤w+g→interfaces O p=0→let S:=(Code.write (circuit p o)).length;let W:=C*(S+w+1)^d
    ∃t,t≤2^hidden O p (O.gate o)*W ∧ SourceAnswer D a O p o t W:=by
  obtain ⟨D,a,A,e,raw⟩:=bare_engine
  refine ⟨D,a,A*16^e,2*e,?_⟩;intro w g b O p o labels zero
  let j:=O.gate o;let Y:=fun _:Fin (arity O p j)=>false
  let S:=(Code.write (circuit p o)).length;let n:=S+w+1;let N:=(bareQuery O p j o Y).length
  have size:N+1≤16*n^2:=by simpa only [zero,Nat.add_zero] using query_size O p j o Y labels
  have poly:A*(N+1)^e≤(A*16^e)*n^(2*e):=by
    calc
      _≤A*(16*n^2)^e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size e)
      _=_:=by rw [mul_pow,←pow_mul,Nat.mul_assoc]
  obtain ⟨t,clock,out⟩:=raw O p o labels zero
  exact ⟨t,clock.trans (Nat.mul_le_mul_left _ poly),Relay.wider _ _ _ _ _ _ _ _ _ _ poly out⟩

end Paper7.CircuitBlocks.Boundary.NoInterface
#print axioms Paper7.CircuitBlocks.Boundary.NoInterface.original_zero_interface
