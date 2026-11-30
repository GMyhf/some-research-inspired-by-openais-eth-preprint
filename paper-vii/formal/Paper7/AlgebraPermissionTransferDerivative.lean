import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Paper7.AlgebraPermissionClauseTransfer

/-! In characteristic zero, all formal partials lower total degree, and
their common kernel consists exactly of the scalar polynomials. -/
namespace Paper7.PermissionTransferDerivative
open Finset MvPolynomial
open scoped BigOperators Classical
variable {I:Type} [DecidableEq I]
abbrev P (I:Type):=MvPolynomial I ℚ

omit [DecidableEq I] in
theorem lower (i:I) (p:P I) (k:ℕ) (bound:p.totalDegree≤k+1):(pderiv i p).totalDegree≤k:=by
  classical
  have eq:(pderiv i) p=∑m∈p.support,(pderiv i) (monomial m (coeff m p)):=by
    rw [←map_sum];exact congrArg (pderiv i) p.as_sum
  rw [eq]
  exact (totalDegree_finset_sum ..).trans (Finset.sup_le (fun m hm=>by
    rw [pderiv_monomial];by_cases hz:m i=0
    · simp [hz]
    · apply (totalDegree_monomial_le ..).trans
      have d:=congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel hz)
      rw [Finsupp.degree_add,Finsupp.degree_single] at d
      have top:=le_totalDegree hm
      change m.degree≤p.totalDegree at top
      change (m-Finsupp.single i 1).degree≤k;omega))

theorem coefficient (i:I) (t:I→₀ℕ) (p:P I):
    coeff t (X i*pderiv i p)=(t i:ℚ)*coeff t p:=by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,mul_add,coeff_add,hp,hq]
  | monomial m r=>
    rw [X_mul_pderiv_monomial,coeff_smul,nsmul_eq_mul]
    by_cases eq:m=t
    · subst t;simp [coeff_monomial]
    · simp [coeff_monomial,eq]

theorem constant (p:P I) (zero:∀i,pderiv i p=0):p=C (coeff 0 p):=by
  classical
  ext t
  by_cases ht:t=0
  · subst t;simp
  · have diff:=Function.ne_iff.mp (show (fun i=>t i)≠(fun _=>0) by intro h;apply ht;ext i;exact congrFun h i)
    obtain ⟨i,hi⟩:=diff
    have h:=coefficient i t p;rw [zero,mul_zero,coeff_zero] at h
    have nz:(t i:ℚ)≠0:=by exact_mod_cast hi
    simpa [coeff_C,ht,Ne.symm ht] using (mul_eq_zero.mp h.symm).resolve_left nz

#print axioms lower
#print axioms coefficient
#print axioms constant
end Paper7.PermissionTransferDerivative
