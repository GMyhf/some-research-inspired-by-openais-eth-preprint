import Paper7.NativeBivariatePostFile
import Paper7.NativeBivariateRadix
import Paper7.NativeBivariateReduction

namespace Paper7.NativeBivariate
open NativeBinary FinitePrecision Polynomial NativeComplexity.IntegerWeightCode
  WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial BigOperators

theorem balanced (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j t,(c i σ j t).natAbs≤2^(b i)) (j:ℕ):
    ((contraction (v*(e-1)+1) c).coeff j).natAbs<2^(NativeIntegerPolynomial.digitBound M v (e*ell) b):=by
  have h:=radix_bound c b height j
  rw [NativeIntegerPolynomial.radixBits_eq,pow_succ] at h
  omega

theorem encoded_size (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j t,(c i σ j t).natAbs≤2^(b i)):
    ((contraction (v*(e-1)+1) c).eval ((2:ℤ)^NativeIntegerPolynomial.radixBits M v (e*ell) b)).natAbs<
      2^(((v*(e-1)+1)*(v*(ell-1)+1))*NativeIntegerPolynomial.radixBits M v (e*ell) b):=by
  let B:=NativeIntegerPolynomial.radixBits M v (e*ell) b
  let N:=(v*(e-1)+1)*(v*(ell-1)+1)
  have h:=NativeSignedRadix.encoded_bound (2^B) ((List.range N).map (contraction (v*(e-1)+1) c).coeff) (by
    intro x hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    exact radix_bound c b height j)
  have value:=NativeSignedRadix.polynomial_digits (contraction (v*(e-1)+1) c) N (code_degree c) ((2^B:ℕ):ℤ)
  rw [value,List.length_map,List.length_range,←pow_mul] at h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [Nat.mul_comm B] at h
  change ((contraction (v*(e-1)+1) c).eval ((2:ℤ)^B)).natAbs<2^(N*B)
  omega

theorem formal_postprocessor:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A d:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^d) ∧
      ∀M v n ell p:ℕ,∀c:Fin v→(Fin M→Bool)→Fin (n+1)→Fin ell→ℤ,∀b:Fin v→ℕ,∀q:ℤ[X],
      (∀i σ j t,(c i σ j t).natAbs≤2^(b i))→ell≤v*(ell-1)+1→
      let k:=NativeIntegerPolynomial.digitBound M v ((n+1)*ell) b
      let U:=v*n+1
      let V:=v*(ell-1)+1
      let h:=(U*V)*(k+1)
      Fields.bits (f (NativeBivariatePost.source k p U V n ell h (PermissionCompanionPolynomial.coeffs (n:=n) q)
        ((contraction U c).eval ((2:ℤ)^(k+1)))))=
        NativeBivariatePost.resultFile p U n ell (PermissionCompanionPolynomial.coeffs (n:=n) q) (contraction U c).coeff:=by
  obtain ⟨D,o,f,A,d,run_,out⟩:=NativeBivariatePost.ordinary
  refine ⟨D,o,f,A,d,run_,?_⟩
  intro M v n ell p c b q height fit
  let k:=NativeIntegerPolynomial.digitBound M v ((n+1)*ell) b
  let U:=v*n+1
  let V:=v*(ell-1)+1
  have large:(contraction U c).natDegree<U*V:=by
    simpa only [Nat.add_sub_cancel] using code_degree c
  have value:=NativeSignedRadix.polynomial_digits (contraction U c) (U*V) large ((2^(k+1):ℕ):ℤ)
  have small:∀j<U*V,((contraction U c).coeff j).natAbs<2^k:=by
    intro j _
    simpa only [Nat.add_sub_cancel] using balanced c b height j
  have size:((contraction U c).eval ((2:ℤ)^(k+1))).natAbs<2^((U*V)*(k+1)):=by
    have h:=encoded_size c b height
    simpa only [NativeIntegerPolynomial.radixBits_eq,Nat.add_sub_cancel] using h
  have call:=out k p U V n ell ((U*V)*(k+1)) (PermissionCompanionPolynomial.coeffs (n:=n) q) (contraction U c).coeff
    small fit (by rw [value];simpa only [Nat.cast_pow,Nat.cast_ofNat] using size)
  rw [value] at call
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using call

theorem row_original (c:Fin v→(Fin M→Bool)→Fin (n+1)→Fin ell→ℤ) (t:ℕ):
    (List.range (v*n+1)).map (fun j=>(contraction (v*n+1) c).coeff ((v*n+1)*t+j))=
      (List.range (v*n+1)).map (fun j=>coefficient c j t):=by
  apply List.map_congr_left
  intro j hj
  have ub:j<v*((n+1)-1)+1:=by simpa only [Nat.add_sub_cancel,List.mem_range] using hj
  have h:=coefficient_exact c j t ub
  simpa only [Nat.add_sub_cancel,Nat.add_comm j] using h

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.formal_postprocessor
#print axioms Paper7.NativeBivariate.row_original
