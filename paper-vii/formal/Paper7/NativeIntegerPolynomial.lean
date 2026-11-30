import Paper7.NativeIntegerContractionBound
import Paper7.AlgebraJetEntrances

/-! Formal integer representatives before the final monic reduction.
Evaluation at a radix is applied here, not to the quotient algebra. -/
namespace Paper7.NativeIntegerPolynomial
open Polynomial
open scoped BigOperators Polynomial

noncomputable def entry (c:Fin r→ℤ):ℤ[X]:=∑i:Fin r,C (c i)*X^i.val
noncomputable def contraction (c:Fin v→(Fin M→Bool)→Fin r→ℤ):ℤ[X]:=∑σ,∏i,entry (c i σ)
def degreeIndex (a:Fin v→Fin r):ℕ:=∑i,(a i).val

theorem degreeIndex_bound (a:Fin v→Fin r):degreeIndex a≤v*(r-1):=by
  calc
    (∑i,(a i).val)≤∑_i:Fin v,(r-1):=Finset.sum_le_sum (fun i _=>by have:=(a i).isLt;omega)
    _=v*(r-1):=by simp

theorem product_expanded (c:Fin v→Fin r→ℤ):
    (∏i,entry (c i))=∑a:Fin v→Fin r,C (∏i,c i (a i))*X^(degreeIndex a):=by
  simp only [entry]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum]
  rfl

theorem coefficient (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (j:ℕ):
    (contraction c).coeff j=
      ∑σ:Fin M→Bool,∑a:Fin v→Fin r,if degreeIndex a=j then ∏i,c i σ (a i) else 0:=by
  simp only [contraction,finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  rw [product_expanded]
  simp only [finset_sum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,eq_comm]

theorem coefficient_zero (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (j:ℕ) (large:v*(r-1)<j):
    (contraction c).coeff j=0:=by
  rw [coefficient]
  apply Finset.sum_eq_zero
  intro σ _
  apply Finset.sum_eq_zero
  intro a _
  rw [if_neg (by have:=degreeIndex_bound a;omega)]

theorem eval_contraction (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (base:ℤ):
    (contraction c).eval base=NativeIntegerMonomial.contraction (fun i σ=>(entry (c i σ)).eval base):=by
  simp only [contraction,eval_finset_sum,eval_prod,NativeIntegerMonomial.contraction]

theorem coefficient_height (c:Fin v→(Fin M→Bool)→Fin r→ℤ) (b:Fin v→ℕ)
    (height:∀i σ j,(c i σ j).natAbs≤2^(b i)) (j:ℕ):
    ((contraction c).coeff j).natAbs≤2^M*r^v*2^(∑i,b i):=by
  have term (σ:Fin M→Bool) (a:Fin v→Fin r):
      |if degreeIndex a=j then ∏i,c i σ (a i) else (0:ℤ)|≤(2:ℤ)^(∑i,b i):=by
    split_ifs
    · rw [Finset.abs_prod,←Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod (fun i _=>abs_nonneg _)
      intro i _
      rw [←Int.natCast_natAbs]
      exact_mod_cast height i σ (a i)
    · simp
  have bound:|(contraction c).coeff j|≤(2:ℤ)^M*(r:ℤ)^v*2^(∑i,b i):=by
    rw [coefficient]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      (∑σ:Fin M→Bool,|∑a:Fin v→Fin r,if degreeIndex a=j then ∏i,c i σ (a i) else (0:ℤ)|)
          ≤∑_:Fin M→Bool,∑_:Fin v→Fin r,(2:ℤ)^(∑i,b i):=by
        apply Finset.sum_le_sum
        intro σ _
        exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun a _=>term σ a))
      _=(2:ℤ)^M*(r:ℤ)^v*2^(∑i,b i):=by simp [mul_assoc]
  rw [←Int.natCast_natAbs] at bound
  exact_mod_cast bound

end Paper7.NativeIntegerPolynomial
#print axioms Paper7.NativeIntegerPolynomial.coefficient_height
#print axioms Paper7.NativeIntegerPolynomial.eval_contraction
