import Paper7.NativeRadixOriginalEntry

namespace Paper7.NativeBivariate
open Polynomial NativeIntegerPolynomial
open scoped Polynomial BigOperators

noncomputable def entry (D:ℕ) (c:Fin e→Fin ell→ℤ):ℤ[X]:=
  ∑i:Fin e,∑j:Fin ell,C (c i j)*X^(i.val+D*j.val)
noncomputable def contraction (D:ℕ) (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ):ℤ[X]:=
  ∑σ,∏a,entry D (c a σ)
def uDegree (a:Fin v→Fin e):ℕ:=∑i,(a i).val
def vDegree (a:Fin v→Fin ell):ℕ:=∑i,(a i).val
noncomputable def coefficient (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (u t:ℕ):ℤ:=
  ∑σ:Fin M→Bool,∑a:Fin v→Fin e,∑b:Fin v→Fin ell,
    if uDegree a=u ∧ vDegree b=t then ∏i,c i σ (a i) (b i) else 0

theorem u_bound (a:Fin v→Fin e):uDegree a≤v*(e-1):=NativeIntegerPolynomial.degreeIndex_bound a
theorem v_bound (a:Fin v→Fin ell):vDegree a≤v*(ell-1):=NativeIntegerPolynomial.degreeIndex_bound a

theorem product_expanded (D:ℕ) (c:Fin v→Fin e→Fin ell→ℤ):
    (∏i,entry D (c i))=
      ∑a:Fin v→Fin e,∑b:Fin v→Fin ell,C (∏i,c i (a i) (b i))*X^(uDegree a+D*vDegree b):=by
  simp only [entry]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [Finset.sum_add_distrib,Finset.mul_sum,uDegree,vDegree]

theorem exponent_injective (a:Fin v→Fin e) (b:Fin v→Fin ell) (u t:ℕ)
    (ub:u<v*(e-1)+1):
    uDegree a+(v*(e-1)+1)*vDegree b=u+(v*(e-1)+1)*t ↔ uDegree a=u ∧ vDegree b=t:=by
  let D:=v*(e-1)+1
  have ab:uDegree a<D:=by have:=u_bound a;omega
  constructor
  · intro eq_
    have rem:=congrArg (fun j=>j%D) eq_
    have quo:=congrArg (fun j=>j/D) eq_
    dsimp only at rem quo
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ab,Nat.mod_eq_of_lt ub] at rem
    rw [Nat.add_mul_div_left _ _ (by omega:0<D),Nat.add_mul_div_left _ _ (by omega:0<D),
      Nat.div_eq_of_lt ab,Nat.div_eq_of_lt ub,Nat.zero_add,Nat.zero_add] at quo
    exact ⟨rem,quo⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem coefficient_exact (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (u t:ℕ)
    (ub:u<v*(e-1)+1):
    (contraction (v*(e-1)+1) c).coeff (u+(v*(e-1)+1)*t)=coefficient c u t:=by
  simp only [contraction,finset_sum_coeff,coefficient]
  apply Finset.sum_congr rfl
  intro σ _
  rw [product_expanded]
  simp only [finset_sum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have iff_:(u+(v*(e-1)+1)*t=uDegree a+(v*(e-1)+1)*vDegree b) ↔ uDegree a=u ∧ vDegree b=t:=
    eq_comm.trans (exponent_injective a b u t ub)
  simp only [iff_]

theorem coefficient_zero (c:Fin v→(Fin M→Bool)→Fin e→Fin ell→ℤ) (u t:ℕ)
    (outside:v*(e-1)<u ∨ v*(ell-1)<t):coefficient c u t=0:=by
  unfold coefficient
  apply Finset.sum_eq_zero
  intro σ _
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rw [if_neg (by have:=u_bound a;have:=v_bound b;omega)]

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.coefficient_exact
#print axioms Paper7.NativeBivariate.coefficient_zero
