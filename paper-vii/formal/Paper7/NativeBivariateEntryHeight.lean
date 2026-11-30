import Paper7.NativeBivariateEntry
import Paper7.NativeBivariateEvaluateFile

namespace Paper7.NativeBivariate
open Polynomial NativeComplexity.IntegerWeightCode
open scoped BigOperators Polynomial

theorem local_balance (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j t,(c i σ j t).natAbs≤2^(b i)) (i:Fin v) (σ:Fin M→Bool) (j:Fin e) (t:Fin ell):
    2*(c i σ j t).natAbs<2^(NativeIntegerPolynomial.radixBits M v (e*ell) b):=by
  have each:b i≤∑j,b j:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have upper:b i+2≤NativeIntegerPolynomial.radixBits M v (e*ell) b:=by
    unfold NativeIntegerPolynomial.radixBits
    omega
  have small:=(height i σ j t)
  have big:=Nat.pow_le_pow_right (n:=2) (by decide) upper
  have pos:=Nat.two_pow_pos (b i)
  rw [pow_add] at big
  norm_num at big
  omega

theorem local_bits (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j t,(c i σ j t).natAbs≤2^(b i)) (D:ℕ) (de:e≤D) (dp:0<D) (el:0<ell)
    (i:Fin v) (σ:Fin M→Bool):
    let B:=NativeIntegerPolynomial.radixBits M v (e*ell) b
    2*((entry D (c i σ)).eval ((2:ℤ)^B)).natAbs<2^(B*(D*ell)):=by
  let B:=NativeIntegerPolynomial.radixBits M v (e*ell) b
  have balance:∀j,2*((entry D (c i σ)).coeff j).natAbs<2^B:=by
    intro j
    rw [entry_coefficient D (c i σ) de dp j]
    unfold rowAt
    split_ifs with ht hi
    · exact local_balance c b height i σ ⟨j%D,hi⟩ ⟨j/D,ht⟩
    · simpa only [Int.natAbs_zero,Nat.mul_zero] using Nat.two_pow_pos B
    · simpa only [Int.natAbs_zero,Nat.mul_zero] using Nat.two_pow_pos B
  have h:=NativeSignedRadix.encoded_bound (2^B) ((List.range (D*ell)).map (entry D (c i σ)).coeff) (by
    intro x hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    exact balance j)
  rw [NativeSignedRadix.polynomial_digits _ (D*ell) (entry_degree D (c i σ) de el dp),
    List.length_map,List.length_range,←pow_mul] at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem evaluation_value (b D:ℕ) (c:Fin e→Fin ell→ℤ):
    NativeBivariateEvaluate.value b D e ell (rowAt c)=(entry D c).eval ((2:ℤ)^b):=by
  have h:=entry_evaluated D c ((2:ℤ)^b)
  rw [←pow_mul] at h
  simpa only [NativeBivariateEvaluate.value,Nat.cast_pow,Nat.cast_ofNat] using h

theorem original_dimensions (v e:ℕ) (vp:0<v) (ep:0<e):e≤v*(e-1)+1:=by
  have h:=Nat.mul_le_mul_right (e-1) vp
  simp only [Nat.one_mul] at h
  omega

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.local_bits
#print axioms Paper7.NativeBivariate.evaluation_value
