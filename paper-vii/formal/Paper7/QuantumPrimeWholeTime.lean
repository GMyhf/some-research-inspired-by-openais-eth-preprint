import Paper7.QuantumPrimeOriginalCall
import Paper7.CircuitBlocksD2OriginalInteger

/-! The time bound of the fixed original circuit evaluator uses the
actual finite list of odd-prime calls on the same graph. No prime
integer answer or coordinate table is included in the initial file. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open NativeDfsControl NativeDfsControl.Files QuantumKernelRequest QuantumKernelRadix
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl
open CircuitBlocks.Boundary.Monomial WordSimulation.MultiTape
def weights (s:Bool) (i:Source):=QuantumKernelRadix.weight s i (radix s i+1)
def primeInput (s:Bool) (i:Source) (q:ℕ):=Batch.source (edges s i) (lefts s i) (rights s i) q i.source
def primeAnswer (s:Bool) (i:Source) (q:ℕ):=Fields.word (Batch.littleReply (weights s i) q)
theorem sum_is_original (s:Bool) (i:Source):NativeIntegerMonomial.contraction (weights s i)=answer s i:=
  QuantumKernelRadix.total s i (radix s i+1)
theorem full_time (s:Bool) (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(i:Source) (T:ℕ→ℕ),
      (∀q<NativeD2ReplySource.count (B s i),q.Prime→q≠2→Decoder.At D d (primeInput s i q) (primeAnswer s i q) (T q))→
      Decoder.At Z o (Fields.word i.source) (Fields.word (answerFile s i))
        (C*(i.source.length+1)^e+6*((Batch.primes (B s i)).map T).sum):=by
  obtain ⟨E,a,J,k,batch_⟩:=Batch.original_integer D d
  obtain ⟨Z,o,A,j,orig⟩:=original_call s E a
  obtain ⟨F,b,req⟩:=(outer s).computes.size_bound
  have poly_:PolyBound (fun n=>A*(n+1)^j+J*(F*(n+1)^b+1)^k):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=poly_
  refine ⟨Z,o,C,e,?_⟩;intro i T valid
  let src:=Batch.original (B s i) (edges s i) (lefts s i) (rights s i) i.source
  have cap:(NativeIntegerMonomial.contraction (weights s i)).natAbs≤2^(B s i):=by rw [sum_is_original];exact (small s i).le
  obtain ⟨u,cost,h⟩:=batch_ (B s i) (edges s i) (lefts s i) (rights s i) i.source (weights s i) T cap valid
  rw [sum_is_original] at h
  have real_:FileCall.Returns E a (Fields.word (originalRequest s i)) (Fields.word (integerAnswer s i)) u u:=by
    unfold originalRequest;rw [Fields.word_bits];exact FileCall.from_clock _ _ _ _ _ h
  obtain ⟨v,fee,done_⟩:=orig i u u real_
  have len:src.1≤F*(i.source.length+1)^b:=by
    have h':=(req i);simpa only [Fields.bits,List.length_ofFn] using h'
  have limited:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) k)
  have billed:=pay i.source.length
  dsimp only at billed
  refine ⟨v,?_,done_.1,done_.2.1,done_.2.2.1⟩
  change u≤J*(src.1+1)^k+6*((Batch.primes (B s i)).map T).sum at cost
  omega
#print axioms full_time
end Paper7.QuantumPrimeRoot
end
