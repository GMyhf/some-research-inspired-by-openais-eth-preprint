import Paper7.NativeRadixEvaluateFile
import Paper7.NativePolynomialQuotient

namespace Paper7.NativeIntegerPolynomial
open NativeBinary FinitePrecision Polynomial NativeComplexity.IntegerWeightCode
open scoped Polynomial BigOperators

def coefficientAt (c:Fin r→ℤ) (j:ℕ):ℤ:=if h:j<r then c ⟨j,h⟩ else 0

theorem entry_value (c:Fin r→ℤ) (base:ℤ):
    evalDigits base ((List.range r).map (coefficientAt c))=(entry c).eval base:=by
  rw [NativeSignedRadix.eval_range,entry,eval_finset_sum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  rw [←Fin.sum_univ_eq_sum_range (fun j=>coefficientAt c j*base^j)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coefficientAt,dif_pos j.isLt]

theorem original_entry_balance (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j,(c i σ j).natAbs≤2^(b i)) (i:Fin v) (σ:Fin M→Bool) (j:Fin r):
    2*(c i σ j).natAbs<2^(radixBits M v r b):=by
  have each:b i≤∑j,b j:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have upper:b i+2≤radixBits M v r b:=by unfold radixBits;omega
  have small:(c i σ j).natAbs≤2^(b i):=height i σ j
  have big:2^(b i+2)≤2^(radixBits M v r b):=Nat.pow_le_pow_right (by decide) upper
  have pos:=Nat.two_pow_pos (b i)
  rw [pow_add] at big
  norm_num at big
  omega

theorem original_entry_bits (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j,(c i σ j).natAbs≤2^(b i)) (i:Fin v) (σ:Fin M→Bool):
    let b':=radixBits M v r b
    let z:=(entry (c i σ)).eval ((2:ℤ)^b')
    2*z.natAbs<2^(b'*r):=by
  have balance:∀j<r,2*(coefficientAt (c i σ) j).natAbs<2^(radixBits M v r b):=by
    intro j hj
    simp only [coefficientAt,dif_pos hj]
    exact original_entry_balance c b height i σ ⟨j,hj⟩
  have h:=NativeSignedRadix.encoded_bound (2^radixBits M v r b)
    ((List.range r).map (coefficientAt (c i σ))) (by
      intro x hx
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
      exact balance j (List.mem_range.mp hj))
  rw [entry_value,List.length_map,List.length_range,←pow_mul] at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end Paper7.NativeIntegerPolynomial
#print axioms Paper7.NativeIntegerPolynomial.entry_value
#print axioms Paper7.NativeIntegerPolynomial.original_entry_bits
