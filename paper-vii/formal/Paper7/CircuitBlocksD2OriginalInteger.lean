import Paper7.CircuitBlocksD2WholeWord

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape

noncomputable def littleReply {M v:ℕ} (weights:Fin v→(Fin M→Bool)→ℤ) (q:ℕ):List Bool:=
  lowFile (M+1) (1+v*(q-2)) (NativeD2ReplyInteger.histogram weights q)

theorem original_integer (D:Decider) (a:Fin D.k):
    ∃E:Decider,∃o:Fin E.k,∃J k:ℕ,∀(B M l r:ℕ) (xs:List Bool) (weights:Fin (l+r)→(Fin M→Bool)→ℤ) (T:ℕ→ℕ),
      (NativeIntegerMonomial.contraction weights).natAbs≤2^B→
      (∀q<NativeD2ReplySource.count B,q.Prime→q≠2→
        Decoder.At D a (source M l r q xs) (Fields.word (littleReply weights q)) (T q))→
      Decoder.At E o (original B M l r xs) (Fields.word (NativeCRTIntegerFile.file B (NativeIntegerMonomial.contraction weights)))
        (J*((original B M l r xs).1+1)^k+6*((primes B).map T).sum):=by
  obtain ⟨X,b,A,i,adapter⟩:=root_adapter D a
  obtain ⟨P,j,f,K,e,post,sign⟩:=sealed_integer
  obtain ⟨E,o,C,d,control⟩:=original_batch X b P j f K e post
  obtain ⟨J,k,limit⟩:=final_polynomial C d A i
  refine ⟨E,o,J,k,?_⟩;intro B M l r xs weights T height actual
  let x:=original B M l r xs;let N:=x.1;let v:=l+r;let w:=M+1;let qs:=primes B
  let coeff:=NativeD2ReplyInteger.histogram weights;let replies:=body w v coeff
  let add:=fun q=>A*((source M l r q xs).1+1)^i;let work:=fun q=>add q+T q
  let env:=envelope B w v (requests B M l r xs)
  have called_:∀q<NativeD2ReplySource.count B,q.Prime→q≠2→
      Scratch.Map.Valid X b (fun q=>Fields.bits (source M l r q xs)) replies work q:=by
    intro q hq prime odd
    have run_:=adapter M l r q xs (littleReply weights q) (coeff q) (T q) (actual q hq prime odd)
      (lowFile_size _ _ _) (lowFile_fields (M+1) (1+(l+r)*(q-2)) (coeff q))
    unfold Scratch.Map.Valid
    rw [Fields.word_bits]
    exact run_
  have solve:=control B M l r xs replies work called_ (reply_fits B M l r xs coeff)
  have correct:f (packet (Scratch.Map.media replies qs) env)=Fields.word (NativeCRTIntegerFile.file B (NativeIntegerMonomial.contraction weights)):=
    sign B M v weights (requests B M l r xs) height
  change Decoder.At E o x (f (packet (Scratch.Map.media replies qs) env)) (C*(N+1)^d+6*(qs.map work).sum) at solve
  rw [correct] at solve
  obtain ⟨t,clock,answer⟩:=solve
  refine ⟨t,?_,answer⟩
  let u:=A*(itemRoom N+1)^i
  have sums:(qs.map work).sum≤qs.length*u+(qs.map T).sum:=
    indexed_sum qs add T u (by
      intro q hq;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;apply Nat.add_le_add_right
      exact item_fits B M l r q xs ((prime_mem B q).mp hq).1)
  have count_:qs.length≤NativeD2ReplySource.count B:=by
    unfold qs primes;exact (List.length_filter_le ..).trans_eq List.length_range
  have size:N=(B+M+l+r+xs.length+xs.length+1)*8:=original_length ..
  have topQ:NativeD2ReplySource.count B≤NativeD2ReplySource.count N:=by
    apply Nat.add_le_add_right;unfold NormalBarrier.Isolation.cap;exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have adjust:=Nat.mul_le_mul_right u (count_.trans topQ)
  have fee:=limit N
  change C*(N+1)^d+6*(NativeD2ReplySource.count N*u)≤J*(N+1)^k at fee
  change t≤J*(N+1)^k+6*(qs.map T).sum
  omega

theorem original_heights (D:Decider) (a:Fin D.k):
    ∃E:Decider,∃o:Fin E.k,∃J k:ℕ,∀(M l r:ℕ) (xs:List Bool) (weights:Fin (l+r)→(Fin M→Bool)→ℤ)
      (h:Fin (l+r)→ℕ) (T:ℕ→ℕ),let B:=M+∑i,h i+2
      (∀i v,(weights i v).natAbs≤2^(h i))→
      (∀q<NativeD2ReplySource.count B,q.Prime→q≠2→
        Decoder.At D a (source M l r q xs) (Fields.word (littleReply weights q)) (T q))→
      Decoder.At E o (original B M l r xs) (Fields.word (NativeCRTIntegerFile.file B (NativeIntegerMonomial.contraction weights)))
        (J*((original B M l r xs).1+1)^k+6*((primes B).map T).sum):=by
  obtain ⟨E,o,J,k,run_⟩:=original_integer D a
  exact ⟨E,o,J,k,fun M l r xs weights h T cap ok=>run_ _ M l r xs weights T (NativeIntegerMonomial.printed_bound weights h cap) ok⟩

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.original_integer
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.original_heights

