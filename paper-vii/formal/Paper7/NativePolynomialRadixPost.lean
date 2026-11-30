import Paper7.NativePolynomialPostFile
import Paper7.NativePolynomialRadix

namespace Paper7.NativeIntegerPolynomial
open NativeBinary FinitePrecision Polynomial NativeComplexity.IntegerWeightCode
  WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial BigOperators

def digitBound (M v r:ℕ) (b:Fin v→ℕ):ℕ:=M+(∑i,b i)+v*Nat.clog 2 (max 2 r)+1

theorem radixBits_eq (M v r:ℕ) (b:Fin v→ℕ):radixBits M v r b=digitBound M v r b+1:=by
  unfold radixBits digitBound
  omega

theorem balanced (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j,(c i σ j).natAbs≤2^(b i)) (j:ℕ):
    ((contraction c).coeff j).natAbs<2^(digitBound M v r b):=by
  have h:=radix_bound c b height j
  rw [radixBits_eq,pow_succ] at h
  omega

theorem encoded_size (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j,(c i σ j).natAbs≤2^(b i)):
    ((contraction c).eval ((2:ℤ)^radixBits M v r b)).natAbs<
      2^((v*(r-1)+1)*radixBits M v r b):=by
  have h:=NativeSignedRadix.encoded_bound (2^radixBits M v r b) (digits c) (by
    intro x hx
    obtain ⟨j,_,eq⟩:=List.mem_map.mp hx
    subst x
    exact radix_bound c b height j)
  have degree:(contraction c).natDegree<v*(r-1)+1:=by have:=degree_bound c;omega
  have value:=NativeSignedRadix.polynomial_digits (contraction c) (v*(r-1)+1) degree ((2^radixBits M v r b:ℕ):ℤ)
  dsimp only [digits] at h
  rw [value,List.length_map,List.length_range,←pow_mul] at h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [Nat.mul_comm (radixBits M v r b)] at h
  omega

theorem formal_postprocessor:
    ∃D:Decider,∃o:Fin D.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃A e:ℕ,
      CircuitLanguages.Preparation.PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀M v n fb:ℕ,∀c:Fin v→(Fin M→Bool)→Fin (n+1)→ℤ,∀b:Fin v→ℕ,∀q:ℤ[X],
      (∀i σ j,(c i σ j).natAbs≤2^(b i))→
      let k:=digitBound M v (n+1) b
      let N:=v*n+1
      let w:=NativeMonicHorner.precision k fb N
      let h:=N*(k+1)
      Fields.bits (f (NativePolynomialPost.source k w N n h (PermissionCompanionPolynomial.coeffs (n:=n) q)
        ((contraction c).eval ((2:ℤ)^(k+1)))) )=
      NativeMonicHorner.resultFile w n N (PermissionCompanionPolynomial.coeffs (n:=n) q) (contraction c).coeff:=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=NativePolynomialPost.ordinary
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro M v n fb c b q height
  let k:=digitBound M v (n+1) b
  let N:=v*n+1
  let w:=NativeMonicHorner.precision k fb N
  have large:(contraction c).natDegree<N:=by
    have h:=degree_bound c
    simpa only [Nat.add_sub_cancel] using Nat.lt_succ_of_le h
  have value:=NativeSignedRadix.polynomial_digits (contraction c) N large ((2^(k+1):ℕ):ℤ)
  have small:∀j<N,((contraction c).coeff j).natAbs<2^k:=fun j _=>balanced c b height j
  have size:((contraction c).eval ((2:ℤ)^(k+1))).natAbs<2^(N*(k+1)):=by
    have h:=encoded_size c b height
    simpa only [radixBits_eq,Nat.add_sub_cancel] using h
  have call:=out k w N n (N*(k+1)) (PermissionCompanionPolynomial.coeffs (n:=n) q) (contraction c).coeff small (by
    rw [value]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using size)
  rw [value] at call
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using call

end Paper7.NativeIntegerPolynomial
#print axioms Paper7.NativeIntegerPolynomial.formal_postprocessor
