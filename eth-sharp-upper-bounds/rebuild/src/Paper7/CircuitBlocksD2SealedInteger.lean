import Paper7.CircuitBlocksD2EnvelopeReturn
import Paper7.CircuitBlocksD2RecordedInteger

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Relativized.Counter WordSimulation.MultiTape

theorem sealed_integer:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun z=>K*(z+1)^e) ∧
    ∀(B M v:ℕ) (weights:Fin v→(Fin M→Bool)→ℤ) (trail:List Bool),
      (NativeIntegerMonomial.contraction weights).natAbs≤2^B→
      let replies:=Scratch.Map.media (body (M+1) v (NativeD2ReplyInteger.histogram weights)) (primes B)
      f (Fields.word (Tagged.pairWord replies (envelope B (M+1) v trail)))=
        Fields.word (NativeCRTIntegerFile.file B (NativeIntegerMonomial.contraction weights)):=by
  obtain ⟨D,a,f,C,i,first_,load_⟩:=return_file
  obtain ⟨E,b,g,H,j,second_,emit⟩:=recorded_integer
  obtain ⟨K,e,full⟩:=PermissionExposedPairFilter.compose_poly first_ second_
  refine ⟨call D a E,slot a b,g∘f,K,e,full,?_⟩
  intro B M v weights trail bound
  change g (f _)=_
  rw [load_]
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (emit B M v weights bound))

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.sealed_integer

