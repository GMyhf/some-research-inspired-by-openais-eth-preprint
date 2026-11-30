import Paper7.CircuitBlocksD2RectFile

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeD2ReplyInteger WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem clean_on_prime (weights:Fin v→(Fin M→Bool)→ℤ) (q:ℕ) (p:q.Prime) (two:q≠2):
    cleaned v (histogram weights) q=histogram weights q:=by
  have odd_:odd q=true:=decide_eq_true ⟨p,two⟩
  funext j
  by_cases valid:j<1+v*(q-2)
  · rw [cleaned,if_pos ⟨odd_,valid⟩]
  · rw [cleaned,if_neg (fun h=>valid h.2),histogram,dif_pos p,NativePrimeHorner.originalCoefficients,dif_neg valid]

theorem recorded_integer:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun z=>K*(z+1)^e) ∧
    ∀(B M v:ℕ) (weights:Fin v→(Fin M→Bool)→ℤ),
      (NativeIntegerMonomial.contraction weights).natAbs≤2^B→
      let replies:=Scratch.Map.media (body (M+1) v (histogram weights)) (primes B)
      Fields.bits (f (RawFamily.binarySource (by decide:3≤252) (NativeD2ReplySource.parameters B (M+1) v) replies))=
        NativeCRTIntegerFile.file B (NativeIntegerMonomial.contraction weights):=by
  obtain ⟨D,a,f,C,i,first_,load_⟩:=rectangle_file
  obtain ⟨E,b,g,H,j,second_,emit⟩:=NativeD2ReplyInteger.ordinary
  obtain ⟨K,e,full⟩:=PermissionExposedPairFilter.compose_poly first_ second_
  refine ⟨call D a E,slot a b,g∘f,K,e,full,?_⟩
  intro B M v weights bound
  have loaded:=load_ B (M+1) v (histogram weights)
  unfold replySource at loaded
  rw [actual_records] at loaded
  change Fields.bits (g (f _))=_
  rw [loaded]
  apply emit _ _ _ _ _ bound
  · intro q _ prime two j hj
    rw [congrFun (clean_on_prime weights q prime two) j]
    exact histogram_small weights q prime j hj
  · intro q _ prime two
    rw [clean_on_prime weights q prime two]
    exact histogram_value weights q prime

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.recorded_integer

