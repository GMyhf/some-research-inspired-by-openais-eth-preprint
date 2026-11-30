import Paper7.NativeBivariateHeight

namespace Paper7.NativeBivariate
open Polynomial NativeIntegerPolynomial
open scoped Polynomial BigOperators

theorem code_coefficient (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (j:ℕ):
    (contraction (v*(e-1)+1) c).coeff j=coefficient c (j%(v*(e-1)+1)) (j/(v*(e-1)+1)):=by
  have h:=coefficient_exact c (j%(v*(e-1)+1)) (j/(v*(e-1)+1)) (Nat.mod_lt _ (by omega))
  simpa only [Nat.mod_add_div] using h

theorem radix_bound (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j k,(c i σ j k).natAbs≤2^(b i)) (j:ℕ):
    2*((contraction (v*(e-1)+1) c).coeff j).natAbs<2^(NativeIntegerPolynomial.radixBits M v (e*ell) b):=by
  rw [code_coefficient]
  let L:=Nat.clog 2 (max 2 (e*ell))
  have rle:e*ell≤2^L:=(le_max_right 2 (e*ell)).trans (Nat.le_pow_clog (by decide:1<2) _)
  have rv:(e*ell)^v≤2^(v*L):=by
    calc (e*ell)^v≤(2^L)^v:=Nat.pow_le_pow_left rle v
         _=2^(v*L):=by rw [←pow_mul,Nat.mul_comm L v]
  have h:(coefficient c (j%(v*(e-1)+1)) (j/(v*(e-1)+1))).natAbs≤2^(M+(∑i,b i)+v*L):=by
    apply (coefficient_height c b height _ _).trans
    calc
      2^M*(e*ell)^v*2^(∑i,b i)≤2^M*2^(v*L)*2^(∑i,b i):=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rv)
      _=2^(M+(∑i,b i)+v*L):=by simp only [pow_add];ring
  have pos:=Nat.two_pow_pos (M+(∑i,b i)+v*L)
  change 2*(coefficient c (j%(v*(e-1)+1)) (j/(v*(e-1)+1))).natAbs<2^(M+(∑i,b i)+v*L+2)
  rw [pow_add]
  norm_num
  omega

theorem recovered (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j k,(c i σ j k).natAbs≤2^(b i)):
    let B:=NativeIntegerPolynomial.radixBits M v (e*ell) b
    let N:=(v*(e-1)+1)*(v*(ell-1)+1)
    NativeSignedRadix.decode (2^B) N ((contraction (v*(e-1)+1) c).eval ((2:ℤ)^B))=
      (List.range N).map (fun j=>coefficient c (j%(v*(e-1)+1)) (j/(v*(e-1)+1))):=by
  let B:=NativeIntegerPolynomial.radixBits M v (e*ell) b
  let N:=(v*(e-1)+1)*(v*(ell-1)+1)
  have h:=NativeSignedRadix.recovered (2^B) (Nat.two_pow_pos _) ((List.range N).map (contraction (v*(e-1)+1) c).coeff)
    (by
      intro x hx
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
      exact radix_bound c b height j)
  rw [NativeSignedRadix.polynomial_digits _ N (code_degree c),List.length_map,List.length_range] at h
  have same:(List.range N).map (contraction (v*(e-1)+1) c).coeff=
      (List.range N).map (fun j=>coefficient c (j%(v*(e-1)+1)) (j/(v*(e-1)+1))):=by
    apply List.map_congr_left
    intro j _
    exact code_coefficient c j
  rw [same] at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.recovered
