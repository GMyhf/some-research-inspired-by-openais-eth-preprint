import Paper7.NativeBivariateCode

namespace Paper7.NativeBivariate
open Polynomial
open scoped Polynomial BigOperators

theorem coefficient_height (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j k,(c i σ j k).natAbs≤2^(b i)) (u t:ℕ):
    (coefficient c u t).natAbs≤2^M*(e*ell)^v*2^(∑i,b i):=by
  have term (σ:Fin M→Bool) (a:Fin v→Fin e) (d:Fin v→Fin ell):
      |if uDegree a=u ∧ vDegree d=t then ∏i,c i σ (a i) (d i) else (0:ℤ)|≤(2:ℤ)^(∑i,b i):=by
    split_ifs
    · rw [Finset.abs_prod,←Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod (fun i _=>abs_nonneg _)
      intro i _
      rw [←Int.natCast_natAbs]
      exact_mod_cast height i σ (a i) (d i)
    · simp
  have bound:|coefficient c u t|≤(2:ℤ)^M*((e:ℤ)*ell)^v*2^(∑i,b i):=by
    rw [coefficient]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      (∑σ:Fin M→Bool,|∑a:Fin v→Fin e,∑d:Fin v→Fin ell,
        if uDegree a=u ∧ vDegree d=t then ∏i,c i σ (a i) (d i) else (0:ℤ)|)
          ≤∑_:Fin M→Bool,∑_:Fin v→Fin e,∑_:Fin v→Fin ell,(2:ℤ)^(∑i,b i):=by
        apply Finset.sum_le_sum
        intro σ _
        apply (Finset.abs_sum_le_sum_abs ..).trans
        apply Finset.sum_le_sum
        intro a _
        exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun d _=>term σ a d))
      _=(2:ℤ)^M*((e:ℤ)*ell)^v*2^(∑i,b i):=by simp [mul_pow,mul_assoc]
  rw [←Int.natCast_natAbs] at bound
  exact_mod_cast bound

theorem code_degree (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ):
    (contraction (v*(e-1)+1) c).natDegree<(v*(e-1)+1)*(v*(ell-1)+1):=by
  let D:=v*(e-1)+1
  let T:=v*(ell-1)+1
  have pos:0<D*T:=Nat.mul_pos (by omega) (by omega)
  have bound:(contraction D c).natDegree≤D*T-1:=by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have high:D*T≤j:=by omega
    simp only [contraction,finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro σ _
    rw [product_expanded]
    simp only [finset_sum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    have ua:=u_bound a
    have vb:=v_bound b
    have mult:D*(vDegree b+1)≤D*T:=Nat.mul_le_mul_left D (by omega)
    have low:uDegree a+D*vDegree b<D*T:=by rw [Nat.mul_succ] at mult;omega
    rw [if_neg (by omega)]
  change (contraction D c).natDegree<D*T
  omega

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.coefficient_height
#print axioms Paper7.NativeBivariate.code_degree
