import Paper7.NativeBivariateHeight

namespace Paper7.NativeBivariate
open Polynomial
open scoped Polynomial BigOperators

variable {S:Type} [CommRing S]
noncomputable def entryAt (c:Fin e→Fin ell→ℤ) (u z:S):S:=
  ∑i:Fin e,∑j:Fin ell,(c i j:S)*u^i.val*z^j.val
noncomputable def value (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (u z:S):S:=
  ∑σ,∏i,entryAt (c i σ) u z

theorem product_value (c:Fin v→Fin e→Fin ell→ℤ) (u z:S):
    (∏i,entryAt (c i) u z)=
      ∑a:Fin v→Fin e,∑b:Fin v→Fin ell,(∏i,(c i (a i) (b i):S))*u^(uDegree a)*z^(vDegree b):=by
  simp only [entryAt]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,uDegree,vDegree]

theorem coefficient_sum (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (u z:S):
    (∑a∈Finset.range (v*(e-1)+1),∑b∈Finset.range (v*(ell-1)+1),
      (coefficient c a b:S)*u^a*z^b)=value c u z:=by
  simp only [coefficient,Int.cast_sum,Int.cast_ite,Int.cast_prod,Int.cast_zero,Finset.sum_mul]
  rw [value]
  simp_rw [product_value]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have ua:uDegree a<v*(e-1)+1:=by have:=u_bound a;omega
  have vb:vDegree b<v*(ell-1)+1:=by have:=v_bound b;omega
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_eq_single (uDegree a)]
  · rw [Finset.sum_eq_single (vDegree b)]
    · simp
    · intro t _ ht;simp [Ne.symm ht]
    · simp [Finset.mem_range.mpr vb]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro s _
    simp [Ne.symm ht]
  · simp [Finset.mem_range.mpr ua]

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.coefficient_sum
