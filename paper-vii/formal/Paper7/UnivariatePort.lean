import Paper7.BooleanSelectors
import Paper7.BoxTop

/-! Embed one genuine univariate polynomial at one specified physical
port. Degree and corner coefficient calculations retain that ownership. -/

namespace Paper7.UnivariatePort

open MvPolynomial
open scoped BigOperators Classical

variable {I R : Type*} [CommRing R]

noncomputable def embed (i : I) : Polynomial R →+* MvPolynomial I R :=
  Polynomial.eval₂RingHom C (X i)

@[simp] theorem embed_C (i : I) (r : R) : embed i (Polynomial.C r)=C r :=
  Polynomial.eval₂_C _ _

@[simp] theorem embed_X (i : I) : embed (R:=R) i Polynomial.X=X i :=
  Polynomial.eval₂_X _ _

theorem value (i : I) (P : Polynomial R) (x : I → R) :
    eval x (embed i P)=P.eval (x i) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq,Polynomial.eval_add]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Polynomial.eval_mul,Polynomial.eval_pow]

theorem collapse (i : I) (P : Polynomial R) : BoxTop.collapse (embed i P)=P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [BoxTop.collapse]

theorem degree [DecidableEq I] (i j : I) (P : Polynomial R) :
    (embed i P).degreeOf j ≤ if i=j then P.natDegree else 0 := by
  rcases subsingleton_or_nontrivial R with hz | hz
  · letI := hz
    rw [Subsingleton.elim (embed i P) 0]
    simp
  letI := hz
  conv_lhs => rw [← P.sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum,map_sum,map_mul,embed_C,map_pow,embed_X]
  apply (degreeOf_sum_le j P.support _).trans
  apply Finset.sup_le
  intro n hn
  apply (degreeOf_C_mul_le ..).trans
  apply (degreeOf_pow_le j (X i : MvPolynomial I R) n).trans
  have hi : (X i : MvPolynomial I R).degreeOf j ≤ if i=j then 1 else 0 := by
    simp [degreeOf_X,eq_comm]
  have hn' := Polynomial.le_natDegree_of_mem_supp n hn
  split_ifs with h
  · subst i
    exact (Nat.mul_le_mul_left n hi).trans (by simpa using hn')
  · simp only [if_neg h] at hi
    simpa using Nat.mul_le_mul_left n hi

variable [Fintype I] [DecidableEq I]

noncomputable def tensor (p : I → Polynomial R) : MvPolynomial I R := ∏ i,embed i (p i)

omit [DecidableEq I] in
theorem tensor_value (p : I → Polynomial R) (x : I → R) :
    eval x (tensor p)=∏ i,(p i).eval (x i) := by simp only [tensor,map_prod,value]

theorem tensor_degree (p : I → Polynomial R) (i : I) :
    (tensor p).degreeOf i≤(p i).natDegree := by
  apply (degreeOf_prod_le i Finset.univ _).trans
  calc
    _≤∑ j,if j=i then (p j).natDegree else 0 := Finset.sum_le_sum (fun j _ => degree j i (p j))
    _=_ := by simp

theorem tensor_top (p : I → Polynomial R) (k : ℕ) (hp : ∀ i,(p i).natDegree≤k) :
    coeff (BoxTop.exponent k) (tensor p)=∏ i,(p i).coeff k := by
  rw [← BoxTop.coefficient _ k (fun i => (tensor_degree p i).trans (hp i))]
  simp only [tensor,map_prod,collapse]
  simpa only [Finset.card_univ] using
    Polynomial.coeff_prod_of_natDegree_le Finset.univ p k (fun i _ => hp i)

#print axioms value
#print axioms degree
#print axioms tensor_degree
#print axioms tensor_top

end Paper7.UnivariatePort
