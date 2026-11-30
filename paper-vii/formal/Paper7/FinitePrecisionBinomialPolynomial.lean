import Paper7.FinitePrecisionCorrelatedCompose
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! The actual rational binomial polynomials used by the periodic masks. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial
open scoped BigOperators

noncomputable def binomialPolynomial (n : ℕ) : MvPolynomial Unit ℚ :=
  C (n.factorial : ℚ)⁻¹ * ∏j∈Finset.range n,(X ()-C (j : ℚ))

theorem binomial_degree (n : ℕ) : (binomialPolynomial n).totalDegree ≤ n := by
  classical
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑_j∈Finset.range n,(1:ℕ) := Finset.sum_le_sum fun j _=>
      (totalDegree_sub _ _).trans (by rw [totalDegree_X,totalDegree_C];decide)
    _ = n := by simp

theorem binomial_eval (n x : ℕ) :
    eval (fun _ : Unit=>(x:ℚ)) (binomialPolynomial n)=(x.choose n : ℚ) := by
  simp only [binomialPolynomial,map_mul,eval_C,map_prod,map_sub,eval_X]
  rw [←descPochhammer_eval_eq_prod_range,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero n) _

noncomputable def newtonPolynomial (D : ℕ) (a : ℕ→ℤ) : MvPolynomial Unit ℚ :=
  ∑j∈Finset.range (D+1),C (a j : ℚ)*binomialPolynomial j

theorem newton_degree (D : ℕ) (a : ℕ→ℤ) : (newtonPolynomial D a).totalDegree ≤ D := by
  apply totalDegree_finsetSum_le
  intro j hj
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C,zero_add]
    exact (binomial_degree j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem newton_eval (D : ℕ) (a : ℕ→ℤ) (x : ℕ) :
    eval (fun _ : Unit=>(x:ℚ)) (newtonPolynomial D a)=
      ((∑j∈Finset.range (D+1),a j*(x.choose j : ℤ) : ℤ) : ℚ) := by
  simp only [newtonPolynomial,map_sum,map_mul,eval_C,binomial_eval,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

#print axioms binomial_eval
#print axioms newton_degree

end Paper7.CorrelatedDegree
