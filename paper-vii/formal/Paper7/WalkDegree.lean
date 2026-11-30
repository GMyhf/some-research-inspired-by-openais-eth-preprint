import Paper7.WalkJoint

namespace Paper7.WalkDegree

open MvPolynomial
open scoped BigOperators Classical

variable {N : ℕ} {R : Type} [CommRing R]

theorem homogeneous (root : Fin N) (k : ℕ) (v : Fin N) :
    (WalkPaths.row (fun i j => (X (.inl (i,j)) : MvPolynomial (WalkCircuit.Input N) R)*X (Sum.inr j))
      root k v).IsHomogeneous (2*k) := by
  induction k generalizing v with
  | zero =>
    simp only [WalkPaths.row,Nat.mul_zero]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ 0
  | succ k ih =>
    rw [WalkPaths.row]
    apply IsHomogeneous.sum
    intro u _
    simpa only [Nat.mul_succ,Nat.reduceAdd] using
      (ih u).mul ((isHomogeneous_X R (Sum.inl (u,v))).mul (isHomogeneous_X R (Sum.inr v)))

def rootInput (root : Fin N) : WalkCircuit.Input N → R :=
  Sum.elim (fun e => if e.1=root ∧ e.2=root then 1 else 0)
    (fun v => if v=root then 1 else 0)

theorem root_eval (root : Fin N) (k : ℕ) (v : Fin N) :
    eval (rootInput root) (WalkPaths.row
      (fun i j => (X (.inl (i,j)) : MvPolynomial (WalkCircuit.Input N) R)*X (.inr j)) root k v)=
      if v=root then 1 else 0 := by
  induction k generalizing v with
  | zero => rw [WalkPaths.row]; split_ifs with h <;> simp [h]
  | succ k ih =>
    rw [WalkPaths.row,map_sum]
    simp_rw [map_mul,ih,eval_X]
    simp only [rootInput,Sum.elim_inl,Sum.elim_inr]
    by_cases hv : v=root
    · subst v
      simp
    · simp [hv]

theorem exact_degree [Nontrivial R] (root : Fin N) (k : ℕ) :
    (WalkJoint.full (R:=R) root k).totalDegree=2*k := by
  apply (homogeneous root k root).totalDegree
  intro hz
  have h := root_eval (R:=R) root k root
  rw [hz,map_zero,if_pos rfl] at h
  exact zero_ne_one h

#print axioms homogeneous
#print axioms root_eval
#print axioms exact_degree

end Paper7.WalkDegree
