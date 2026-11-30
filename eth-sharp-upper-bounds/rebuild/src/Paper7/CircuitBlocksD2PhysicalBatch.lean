import Paper7.CircuitBlocksD2SealedInteger
import Paper7.CircuitBlocksD2BatchFees

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Relativized.Counter WordSimulation.MultiTape

def packet (ys env:List Bool):Input:=Fields.word (Tagged.pairWord ys env)

theorem packet_length (ys env:List Bool):(packet ys env).1=2*ys.length+1+env.length:=by
  change (Tagged.pairWord ys env).length=_
  simp only [Tagged.pairWord,List.length_append,ResidueSegments.unary_length];omega

theorem original_batch (D:Decider) (a:Fin D.k) (P:Decider) (b:Fin P.k) (result:Input→Input) (K e:ℕ)
    (post:PrintsWithin P b result (fun n=>K*(n+1)^e)):
    ∃E:Decider,∃o:Fin E.k,∃C d:ℕ,∀(B M l r:ℕ) (xs:List Bool) (reply:ℕ→List Bool) (T:ℕ→ℕ),
      let N:=(original B M l r xs).1;let qs:=primes B;let ys:=Scratch.Map.media reply qs
      let env:=envelope B (M+1) (l+r) (requests B M l r xs)
      (∀q<NativeD2ReplySource.count B,q.Prime→q≠2→
        Scratch.Map.Valid D a (fun q=>Fields.bits (source M l r q xs)) reply T q)→
      ys.length≤replyRoom N→
      Decoder.At E o (original B M l r xs) (result (packet ys env)) (C*(N+1)^d+6*(qs.map T).sum):=by
  obtain ⟨F,h,begin_,A,i,start_,framed_⟩:=envelope_file
  obtain ⟨G,j,inner,H,v,unwrap,del⟩:=payload_file
  obtain ⟨C,d,poly⟩:=overhead_polynomial A i H v K e
  let S:=Scratch.Map.device D a;let idx:=Scratch.Map.output D a
  let ready:=call G j S;let at_:=slot j idx
  let hold:=PairMedia.pack ready at_;let rec_:=PairMedia.port ready at_
  refine ⟨call (call F h hold) (slot h rec_) P,slot (slot h rec_) b,C,d,?_⟩
  intro B M l r xs reply T
  let x:=original B M l r xs;let N:=x.1;let records:=requests B M l r xs;let qs:=primes B;let ys:=Scratch.Map.media reply qs
  let env:=envelope B (M+1) (l+r) records;let size:=env.length;let Gs:=ys.length;let nsum:=(qs.map T).sum
  dsimp only
  intro d1 replySize
  have first_:Decoder.At F h x (Fields.word env) (A*(N+1)^i):=by rw [←framed_];exact start_ x
  have unframe:Decoder.At G j (Fields.word env) (Fields.word records) (H*(size+1)^v):=by
    rw [←del B (M+1) (l+r) records];exact unwrap (Fields.word env)
  have count_:=actual_batch D a B M l r xs reply T d1
  have called_:Decoder.At S idx (Fields.word records) (Fields.word ys)
      (15*records.length+4*Gs+6*nsum+2):=by
    obtain ⟨t,le,done_⟩:=count_
    have fee:=media_budget qs (fun q=>source M l r q xs) reply T
    change _≤15*records.length+4*Gs+6*nsum at fee
    exact ⟨t,le.trans (Nat.add_le_add_right fee 2),done_⟩
  have got:=Decoder.thenAt unframe called_
  have kept:=Decoder.packed got
  have cast_:Decoder.At hold rec_ (Fields.word env) (packet ys env)
      (3*size+5+1+(H*(size+1)^v+1+(15*records.length+4*Gs+6*nsum+2))+1+PairMedia.fee Gs size):=by
    simpa only [Fields.bits_word] using kept
  have all_:=Decoder.thenAt (Decoder.thenAt first_ cast_) (post (packet ys env))
  obtain ⟨t,lt,answer⟩:=all_;refine ⟨t,?_,answer⟩
  have lim:size≤N+A*(N+1)^i:=Decoder.size first_
  have recBound:records.length≤size:=by change _≤(envelope _ _ _ records).length;simp only [envelope,List.length_append];omega
  have room:Gs≤replyRoom N:=replySize
  have o1:H*(size+1)^v≤H*(N+A*(N+1)^i+1)^v:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have o2:K*((packet ys env).1+1)^e≤K*(2*replyRoom N+1+(N+A*(N+1)^i)+1)^e:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;rw [packet_length];change 2*Gs+1+size+1≤_;omega
  have upper:=poly N
  unfold overhead at upper
  dsimp only at upper
  unfold PairMedia.fee at lt
  change t≤A*(N+1)^i+1+(3*size+5+1+(H*(size+1)^v+1+(15*records.length+4*Gs+6*nsum+2))+1+(5*Gs+2*size+6))+1+K*((packet ys env).1+1)^e at lt
  change t≤C*(N+1)^d+6*nsum
  omega

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.original_batch

