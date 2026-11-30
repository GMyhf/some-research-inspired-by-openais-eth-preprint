import Paper7.NativeIntegerMonomial

namespace Paper7.NativeIntegerMonomial
open scoped BigOperators

theorem original_bound (weights:Fin v→(Fin M→Bool)→ℤ) (b:Fin v→ℕ)
    (height:∀i σ,(weights i σ).natAbs≤2^(b i)):
    (contraction weights).natAbs≤2^(M+∑i,b i):=by
  have each (σ:Fin M→Bool):|∏i,weights i σ|≤(2:ℤ)^(∑i,b i):=by
    rw [Finset.abs_prod,←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun i _=>abs_nonneg _)
    intro i _
    rw [←Int.natCast_natAbs]
    exact_mod_cast height i σ
  have h:|contraction weights|≤(2:ℤ)^(M+∑i,b i):=by
    unfold contraction
    calc
      |∑σ:Fin M→Bool,∏i,weights i σ|≤∑σ:Fin M→Bool,|∏i,weights i σ|:=Finset.abs_sum_le_sum_abs ..
      _≤∑_:Fin M→Bool,(2:ℤ)^(∑i,b i):=Finset.sum_le_sum (fun σ _=>each σ)
      _=(2:ℤ)^M*(2:ℤ)^(∑i,b i):=by simp
      _=(2:ℤ)^(M+∑i,b i):=(pow_add _ _ _).symm
  rw [←Int.natCast_natAbs] at h
  exact_mod_cast h

theorem printed_bound (weights:Fin v→(Fin M→Bool)→ℤ) (b:Fin v→ℕ)
    (height:∀i σ,(weights i σ).natAbs≤2^(b i)):
    (contraction weights).natAbs≤2^(M+∑i,b i+2):=
  (original_bound weights b height).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Paper7.NativeIntegerMonomial
#print axioms Paper7.NativeIntegerMonomial.printed_bound
