import Paper7.AlgebraPermissionTransferAxis
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Polynomial.Roots

/-! A form of exact degree h on the four entries restricts to a
univariate polynomial of degree at most h along every affine pencil.
All interpolation nodes and coefficients are rational. -/
namespace Paper7.PermissionTransferLine
open Finset MvPolynomial
open scoped Classical BigOperators
variable {I:Type} [Fintype I]

def Hom (p:MvPolynomial I ℚ) (h:ℕ):Prop:=∀m∈p.support,(∑i:I,m i)=h

noncomputable def line (p:MvPolynomial I ℚ) (a b:I→ℚ):Polynomial ℚ:=
  ∑m∈p.support,Polynomial.C (coeff m p)*∏j:I,(Polynomial.C (a j)+Polynomial.X*Polynomial.C (b j))^(m j)

theorem eval_terms (p:MvPolynomial I ℚ) (x:I→ℚ):
    eval x p=∑m∈p.support,coeff m p*∏j:I,x j^m j:=by
  classical
  conv_lhs=>arg 2;rw [p.as_sum]
  simp only [map_sum,eval_monomial]
  apply sum_congr rfl;intro m _;congr 1;exact Finsupp.prod_fintype _ _ (fun _=>pow_zero _)

theorem actual (p:MvPolynomial I ℚ) (a b:I→ℚ) (t:ℚ):
    (line p a b).eval t=eval (fun j=>a j+t*b j) p:=by
  rw [eval_terms];simp only [line,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X]

theorem degree (p:MvPolynomial I ℚ) (hp:Hom p h) (a b:I→ℚ):(line p a b).natDegree≤h:=by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le;intro m hm
  apply (Polynomial.natDegree_mul_le ..).trans
  rw [Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  calc _≤∑i:I,m i:=by
         apply sum_le_sum;intro i _
         apply (Polynomial.natDegree_pow_le ..).trans
         have bound:(Polynomial.C (a i)+Polynomial.X*Polynomial.C (b i)).natDegree≤1:=
           (Polynomial.natDegree_add_le ..).trans (max_le (by simp) ((Polynomial.natDegree_mul_le ..).trans (by simp)))
         simpa only [mul_one] using Nat.mul_le_mul_left (m i) bound
       _=h:=hp m hm

theorem scale (p:MvPolynomial I ℚ) (hp:Hom p h) (a:ℚ) (x:I→ℚ):
    eval (fun i=>a*x i) p=a^h*eval x p:=by
  classical
  rw [eval_terms,eval_terms,mul_sum];apply sum_congr rfl;intro m hm
  simp_rw [mul_pow];rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hp m hm];ring

theorem extend (p:MvPolynomial I ℚ) (hp:Hom p h) (a b:I→ℚ) (i:Fin 3)
    (zero:∀k:Fin (h+1),eval (fun j=>a j+PermissionTransferAxis.point i k.val*b j) p=0):
    ∀t:ℚ,eval (fun j=>a j+t*b j) p=0:=by
  have fit:(line p a b).natDegree<Fintype.card (Fin (h+1)):=by
    rw [Fintype.card_fin];exact Nat.lt_succ_of_le (degree p hp a b)
  have distinct:Function.Injective (fun k:Fin (h+1)=>PermissionTransferAxis.point i k.val):=
    (PermissionTransferAxis.strict i).injective.comp Fin.val_injective
  have vanish:=Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (line p a b) distinct (fun k=>(actual p a b _).trans (zero k)) fit
  intro t;rw [←actual,vanish,Polynomial.eval_zero]

#print axioms degree
#print axioms scale
#print axioms extend
end Paper7.PermissionTransferLine
