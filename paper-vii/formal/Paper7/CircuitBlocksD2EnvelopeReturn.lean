import Paper7.CircuitBlocksD2EnvelopePayload

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Relativized.Counter WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open Emit

def afterPair (n:Term k):Term k:=(n.plus n).plus (.constant 1)
def capturedDims (B n v:Term k):Fin 3→Term k:=![B,n,v]
def regain (R B n v:Term k):Plan k:=
  NativeGraphFrame.frame (by decide:3≤252) (fun i=>NativeGraphFrame.unary (by decide:3≤252) i (capturedDims B n v i)) (interval (succT R) R)
def unpackAfter (N R:Term k):Plan k:=
  triple N (afterPair R) (regain R.up.up.up index.up.up index.up index)
def unpack (N:Term k):Plan k:=bindUnary N (.constant 0) (unpackAfter N.up index)

theorem regained (R B n v:Term k) (z:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ) (xs:List Bool)
    (len:R.eval z=xs.length) (data_:view m (xs.length+1) xs.length=xs) (space:xs.length+1+xs.length≤cap)
    (fit:xs.length≤U) (par:B.eval z≤U ∧ n.eval z≤U ∧ v.eval z≤U):
    text_ U m cap (regain R B n v) z=Fields.bits (RawFamily.binarySource (by decide:3≤252)
      (NativeD2ReplySource.parameters (B.eval z) (n.eval z) (v.eval z)) xs):=by
  have original:(fun i=>(capturedDims B n v i).eval z)=NativeD2ReplySource.parameters (B.eval z) (n.eval z) (v.eval z):=by
    funext i;fin_cases i <;>rfl
  have room:∀i,(capturedDims B n v i).eval z≤U:=by intro i;fin_cases i <;>first | exact par.1 | exact par.2.1 | exact par.2.2
  have src:(succT R).eval z=xs.length+1:=congrArg (·+1) len
  have value:=interval_ (succT R) R U z m cap (len ▸ fit) (by rw [src,len];exact space)
  rw [src,len,data_] at value
  rw [regain,NativeGraphFrame.framed _ _ _ _ _ _ _ room,value,original]

theorem recovered (B n v:ℕ) (xs trail:List Bool):
    let raw:=Tagged.pairWord xs (envelope B n v trail);let N:=raw.length
    text_ (N+1) (memory raw) (N+N+1) (unpack incoming) (fun _=>N)=
      Fields.bits (RawFamily.binarySource (by decide:3≤252) (NativeD2ReplySource.parameters B n v) xs):=by
  let rest:=envelope B n v trail;let raw:=Tagged.pairWord xs rest;let N:=raw.length;let R:=xs.length;let U:=N+1;let cap:=N+N+1;let at_:=R+R+1
  let z:=fun _:Fin 1=>N;let h:=extend z R;let e:=extend (extend (extend h B) n) v
  have shape:N=R+1+(R+rest.length):=by simp only [N,raw,R,Tagged.pairWord,List.length_append,ResidueSegments.unary_length]
  have pars: B≤N ∧ n≤N ∧ v≤N:=by dsimp [rest,envelope] at shape;simp only [List.length_append,ResidueSegments.unary_length] at shape;omega
  have head:=view_split (memory raw) 0 (Fields.unary R) (xs++rest) (memory_view raw)
  rw [ResidueSegments.unary_length,Nat.zero_add] at head
  have pieces:=view_split (memory raw) (R+1) xs rest head.2
  have correct: view (memory raw) at_ rest.length=rest:=by
    have eq:R+1+xs.length=at_:=by dsimp [at_,R];omega
    rw [←eq];exact pieces.2
  have address:(afterPair (index:Term 2)).eval h=at_:=by change index.eval h+index.eval h+1=at_;rw [index_value]
  have read_:=unary_bind incoming (.constant 0) (unpackAfter incoming.up index) z (memory raw) cap U R head.1
    (by change R≤N;omega) le_rfl (by change 0+N<N+N+1;omega)
  have grouped:=group_value incoming.up (afterPair index) (regain (index:Term 2).up.up.up index.up.up index.up index) h
    (memory raw) cap U B n v trail (by rw [address];exact correct)
    (by rw [address,Term.lifted];change at_+rest.length≤N;dsimp [at_];omega)
    (by rw [Term.lifted];rfl) (by rw [Term.lifted];change N+N<N+N+1;omega)
  have rv:(index:Term 2).up.up.up.eval e=R:=by rw [Term.lifted,Term.lifted,Term.lifted,index_value]
  have bv:(index:Term 3).up.up.eval e=B:=by rw [Term.lifted,Term.lifted,index_value]
  have nv:(index:Term 4).up.eval e=n:=by rw [Term.lifted,index_value]
  have vv:(index:Term 5).eval e=v:=index_value ..
  have result:=regained (index:Term 2).up.up.up index.up.up index.up index e (memory raw) cap U xs rv pieces.1
    (by change R+1+R≤N+N+1;omega) (by change R≤N+1;omega) (by rw [bv,nv,vv];dsimp [U];omega)
  rw [bv,nv,vv] at result;exact read_.trans (grouped.trans result)

theorem return_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun n=>K*(n+1)^e) ∧
    ∀(B n v:ℕ) (xs trail:List Bool),f (Fields.word (Tagged.pairWord xs (envelope B n v trail)))=
      RawFamily.binarySource (by decide:3≤252) (NativeD2ReplySource.parameters B n v) xs:=by
  obtain ⟨D,a,f,K,e,run_,write⟩:=bare_stream (unpack incoming)
  refine ⟨D,a,f,K,e,run_,?_⟩;intro B n v xs trail
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word ((write _).trans (recovered B n v xs trail))).trans (Fields.word_bits _))

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.return_file

