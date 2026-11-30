import Paper7.CircuitBlocksD2RootMetadata
import Paper7.CircuitBlocksD2RootRow
import Paper7.CircuitBlocksD2PhysicalBatch

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Relativized.Counter WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem source_length (M l r q:ℕ) (xs:List Bool):
    (source M l r q xs).1=(M+l+r+q+(M+1)+(1+(l+r)*(q-2))+xs.length+1)*8:=by
  change (RawFamily.file (numbers M l r q) xs).length*8=_
  simp only [RawFamily.file,RawFamily.header,numbers,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add];rfl

def adapterCost (A i H j K e N:ℕ):ℕ:=
  let prep:=A*(N+1)^i;let env:=N+prep;let y:=(N+1)^2
  prep+1+(3*env+5+1+(H*(env+1)^j+1)+1+(5*y+2*env+6))+1+K*(2*y+1+env+1)^e

theorem adapter_polynomial (A i H j K e:ℕ):∃C d:ℕ,∀N,adapterCost A i H j K e N≤C*(N+1)^d:=by
  change PolyBound (adapterCost A i H j K e)
  unfold adapterCost
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow

theorem root_adapter (D:Decider) (a:Fin D.k):
    ∃E:Decider,∃o:Fin E.k,∃C d:ℕ,∀(M l r q:ℕ) (xs ys:List Bool) (c:ℕ→ℕ) (T:ℕ),
      let x:=source M l r q xs;let p:=M+1;let ell:=1+(l+r)*(q-2)
      Decoder.At D a x (Fields.word ys) T→ys.length=p*ell→firstWords (memory ys) p ell 1 c→
      Decoder.At E o x (Fields.word (NativeMoment.indexFile p ell c)) (C*(x.1+1)^d+T):=by
  obtain ⟨F,h,f,A,i,start_,stored⟩:=retained_request
  obtain ⟨G,j,g,H,v,extract_,stripped⟩:=payload_file
  obtain ⟨P,b,result,K,e,finish_,completed⟩:=ground_file
  obtain ⟨C,d,poly⟩:=adapter_polynomial A i H v K e
  let ready:=call G j D;let at_:=slot j a
  let hold:=PairMedia.pack ready at_;let rec_:=PairMedia.port ready at_
  refine ⟨call (call F h hold) (slot h rec_) P,slot (slot h rec_) b,C,d,?_⟩
  intro M l r q xs ys c T
  let x:=source M l r q xs;let N:=x.1;let p:=M+1;let ell:=1+(l+r)*(q-2)
  let env:=envelope p ell 1 (Fields.bits x);let L:=env.length;let Y:=ys.length
  dsimp only;intro body_ length_ first_
  have prepared:Decoder.At F h x (Fields.word env) (A*(N+1)^i):=by rw [←stored];exact start_ x
  have stripped_:Decoder.At G j (Fields.word env) x (H*(L+1)^v):=by
    have val:g (Fields.word env)=x:=(stripped p ell 1 (Fields.bits x)).trans (Fields.word_bits x)
    rw [←val];exact extract_ (Fields.word env)
  have joined:=Decoder.thenAt stripped_ body_
  have paired:=Decoder.packed joined
  have saved_:Decoder.At hold rec_ (Fields.word env) (packet ys env)
    (3*L+5+1+(H*(L+1)^v+1+T)+1+PairMedia.fee Y L):=by simpa only [Fields.bits_word] using paired
  have output_:Decoder.At P b (packet ys env) (Fields.word (NativeMoment.indexFile p ell c)) (K*((packet ys env).1+1)^e):=by
    rw [←completed p ell 1 ys (Fields.bits x) c (by decide) first_];exact finish_ (packet ys env)
  obtain ⟨t,limit,answer⟩:=Decoder.thenAt (Decoder.thenAt prepared saved_) output_
  refine ⟨t,?_,answer⟩
  have envBound:L≤N+A*(N+1)^i:=Decoder.size prepared
  have size:N=(M+l+r+q+(M+1)+(1+(l+r)*(q-2))+xs.length+1)*8:=source_length ..
  have y:Y≤(N+1)^2:=by
    rw [pow_two];change ys.length≤_;rw [length_]
    apply Nat.mul_le_mul <;>omega
  have h1:H*(L+1)^v≤H*(N+A*(N+1)^i+1)^v:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h2:K*((packet ys env).1+1)^e≤K*(2*(N+1)^2+1+(N+A*(N+1)^i)+1)^e:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;rw [packet_length];change 2*Y+1+L+1≤_;omega
  have overall:=poly N
  unfold adapterCost at overall;dsimp only at overall
  unfold PairMedia.fee at limit
  change t≤C*(N+1)^d+T
  omega

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.root_adapter

