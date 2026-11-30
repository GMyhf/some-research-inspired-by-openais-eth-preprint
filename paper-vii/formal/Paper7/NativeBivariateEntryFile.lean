import Paper7.NativeBivariateEntryHeight

namespace Paper7.NativeBivariate
open NativeBinary FinitePrecision Polynomial NativeComplexity.IntegerWeightCode
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial BigOperators

theorem original_evaluation:
    ∃D:Decider,∃o:Fin D.k,∃g:Input→Input,∃A d:ℕ,
      PrintsWithin D o g (fun N=>A*(N+1)^d) ∧
      ∀M v e ell:ℕ,∀c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ,∀b:Fin v→ℕ,
      (∀i σ j t,(c i σ j t).natAbs≤2^(b i))→0<e→0<ell→
      ∀i:Fin v,∀σ:Fin M→Bool,
      let B:=NativeIntegerPolynomial.radixBits M v (e*ell) b
      let U:=v*(e-1)+1
      let k:=B*(U*ell)
      Fields.bits (g (NativeBivariateEvaluate.source B U e ell k (rowAt (c i σ))))=
        NativeBivariateEvaluate.resultFile k ((entry U (c i σ)).eval ((2:ℤ)^B)):=by
  obtain ⟨D,o,g,A,d,run_,out⟩:=NativeBivariateEvaluate.ordinary
  refine ⟨D,o,g,A,d,run_,?_⟩
  intro M v e ell c b height ep el i σ
  let B:=NativeIntegerPolynomial.radixBits M v (e*ell) b
  let U:=v*(e-1)+1
  let k:=B*(U*ell)
  have vp:0<v:=by have:=i.isLt;omega
  have h:=local_bits c b height U (original_dimensions v e vp ep) (by dsimp [U];omega) el i σ
  have small:(NativeBivariateEvaluate.value B U e ell (rowAt (c i σ))).natAbs<2^k:=by
    rw [evaluation_value]
    change 2*((entry U (c i σ)).eval ((2:ℤ)^B)).natAbs<2^k at h
    omega
  have final_:=out B U e ell k (rowAt (c i σ)) small
  rw [evaluation_value] at final_
  exact final_

theorem original_source_length (b U e ell k:ℕ) (c:ℕ→ℕ→ℤ):
    (NativeBivariateEvaluate.source b U e ell k c).1=8*(b+U+e+ell+k+(e*ell)*(k+1)+1):=by
  change (RawFamily.file (NativeBivariateEvaluate.params b U e ell k)
    (NativeBivariateEvaluate.rawFile k e ell c)).length*8=_
  simp only [RawFamily.file,RawFamily.header,NativeBivariateEvaluate.params,List.length_append,
    List.length_replicate,List.length_map,List.length_nil,List.length_singleton,Nat.zero_add]
  have length:(NativeBivariateEvaluate.rawFile k e ell c).length=(e*ell)*(k+1):=
    NativeMoment.blocks_length (k+1) (e*ell) _ (fun _=>encode_length _)
  rw [length]
  change (b+U+e+ell+k+(e*ell)*(k+1)+1)*8=_
  ring

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.original_evaluation
#print axioms Paper7.NativeBivariate.original_source_length
