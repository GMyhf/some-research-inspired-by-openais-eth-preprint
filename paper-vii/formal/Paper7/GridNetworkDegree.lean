import Paper7.GridNetwork

namespace Paper7.GridNetwork

open MvPolynomial
open scoped BigOperators Classical

variable {R E V W : Type} [CommRing R] [Nontrivial R]
  [Fintype E] [DecidableEq E] [Fintype V] [Fintype W] {k : ℕ}

omit [Fintype E] [DecidableEq E] [Fintype V] [Fintype W] in
theorem left_degree (b : Bool) : (GridDualPair.left (R:=R) b).natDegree≤1 := by
  cases b <;> simp [GridDualPair.left]

omit [Fintype E] [DecidableEq E] [Fintype V] [Fintype W] in
theorem right_degree (f : Polynomial R) (hf : 2≤f.natDegree) (b : Bool) :
    (GridDualPair.right f b).natDegree≤f.natDegree-1 := by
  cases b
  · simp only [GridDualPair.right,Bool.false_eq_true,if_false]
    apply (Polynomial.natDegree_mul_le ..).trans
    have ha := Polynomial.natDegree_add_le Polynomial.X (Polynomial.C (f.coeff (f.natDegree-1)))
    simp only [Polynomial.natDegree_X,Polynomial.natDegree_C,max_eq_left (Nat.zero_le _)] at ha
    rw [Polynomial.natDegree_X_pow]
    omega
  · simp only [GridDualPair.right,if_true,Polynomial.natDegree_X_pow]
    omega

theorem degree (node : Fin k → R) (hk : 2≤k) (left : E → V) (right : E → W)
    (A : ∀ v,(PortPolynomial.Port left v → Bool) → R)
    (B : ∀ w,(PortPolynomial.Port right w → Bool) → R) (e : E) :
    (polynomial node left right A B).degreeOf e≤k := by
  rw [expansion]
  apply (degreeOf_sum_le e Finset.univ _).trans
  apply Finset.sup_le
  intro x _
  apply (degreeOf_sum_le e Finset.univ _).trans
  apply Finset.sup_le
  intro y _
  apply (degreeOf_C_mul_le ..).trans
  apply (UnivariatePort.tensor_degree _ e).trans
  apply (Polynomial.natDegree_mul_le ..).trans
  have ha := left_degree (R:=R) (x e)
  have hb := right_degree (GridInterpolation.vanishing node)
    (by simpa only [GridInterpolation.vanishing_degree] using hk) (y e)
  rw [GridInterpolation.vanishing_degree] at hb
  omega

#print axioms left_degree
#print axioms right_degree
#print axioms degree

end Paper7.GridNetwork
