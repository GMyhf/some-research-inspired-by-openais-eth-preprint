import Paper7.NativeIntegerPolynomial
import Paper7.NativeRadixDigits

namespace Paper7.NativeIntegerPolynomial
open Polynomial NativeComplexity.IntegerWeightCode
open scoped BigOperators Polynomial

def radixBits (M v r:ℕ) (b:Fin v→ℕ):ℕ:=M+(∑i,b i)+v*Nat.clog 2 (max 2 r)+2
noncomputable def digits (c:Fin v→(Fin M→Bool)→Fin r→ℤ):List ℤ:=
  (List.range (v*(r-1)+1)).map (contraction c).coeff

theorem degree_bound (c:Fin v→(Fin M→Bool)→Fin r→ℤ):
    (contraction c).natDegree≤v*(r-1):=by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  exact fun j hj=>coefficient_zero c j hj

theorem radix_bound (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j,(c i σ j).natAbs≤2^(b i)) (j:ℕ):
    2*((contraction c).coeff j).natAbs<2^(radixBits M v r b):=by
  let L:=Nat.clog 2 (max 2 r)
  have rle:r≤2^L:=(le_max_right 2 r).trans (Nat.le_pow_clog (by decide:1<2) (max 2 r))
  have rv:r^v≤2^(v*L):=by
    calc r^v≤(2^L)^v:=Nat.pow_le_pow_left rle v
         _=2^(v*L):=by rw [←pow_mul,Nat.mul_comm L v]
  have h:((contraction c).coeff j).natAbs≤2^(M+(∑i,b i)+v*L):=by
    apply (coefficient_height c b height j).trans
    calc
      2^M*r^v*2^(∑i,b i)≤2^M*2^(v*L)*2^(∑i,b i):=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rv)
      _=2^(M+(∑i,b i)+v*L):=by simp only [pow_add];ring
  have pos:0<2^(M+(∑i,b i)+v*L):=Nat.two_pow_pos _
  change 2*((contraction c).coeff j).natAbs<2^(M+(∑i,b i)+v*L+2)
  rw [pow_add]
  norm_num
  omega

theorem recovered (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j,(c i σ j).natAbs≤2^(b i)):
    NativeSignedRadix.decode (2^radixBits M v r b) (v*(r-1)+1)
      ((contraction c).eval ((2:ℤ)^radixBits M v r b))=digits c:=by
  have h:=NativeSignedRadix.recovered (2^radixBits M v r b) (Nat.two_pow_pos _) (digits c) (by
    intro x hx
    obtain ⟨j,_,eq⟩:=List.mem_map.mp hx
    subst x
    exact radix_bound c b height j)
  have degree:(contraction c).natDegree<v*(r-1)+1:=by have:=degree_bound c;omega
  have val_:=NativeSignedRadix.polynomial_digits (contraction c) (v*(r-1)+1) degree
    ((2^radixBits M v r b:ℕ):ℤ)
  change evalDigits ((2^radixBits M v r b:ℕ):ℤ) (digits c)=_ at val_
  rw [val_] at h
  simpa only [digits,List.length_map,List.length_range,Nat.cast_pow,Nat.cast_ofNat] using h

end Paper7.NativeIntegerPolynomial
#print axioms Paper7.NativeIntegerPolynomial.recovered
