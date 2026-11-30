import Paper7.MainLayoutWalk
import Mathlib.Algebra.Polynomial.BigOperators

/-! Actual univariate replacement coefficients. The mismatched coordinates
are killed by a polynomial of degree bounded by the swap walk support. -/

namespace Paper7.MainLayout
open scoped BigOperators Polynomial
open Polynomial

variable {T A : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]

noncomputable def bump (nodes:T→ℚ) (u v:Label T A) : ℚ[X] :=
  ∏ t∈mismatch u v, (1-C ((nodes t)⁻¹)*X)

noncomputable def row (p:ℚ[X]) (nodes:T→ℚ) (u v:Label T A) : ℚ[X] :=
  C ((if u=v then 1 else 0)-matrix p u v)+C (matrix p u v)*bump nodes u v

omit [Fintype A] [DecidableEq T] in
theorem bump_degree (nodes:T→ℚ) (u v:Label T A) : (bump nodes u v).natDegree≤(mismatch u v).card := by
  apply (natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ _t∈mismatch u v, 1 := Finset.sum_le_sum (fun _ _ =>
      (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X_le)))
    _ = _ := by simp

omit [Fintype A] [DecidableEq T] in
theorem bump_at_zero (nodes:T→ℚ) (u v:Label T A) : (bump nodes u v).eval 0=1 := by
  simp [bump,eval_prod]

omit [Fintype A] [DecidableEq T] in
theorem bump_at_mismatch (nodes:T→ℚ) (nonzero:∀t,nodes t≠0) (u v:Label T A) (t:T)
    (diff : (v t).1≠(u t).2) : (bump nodes u v).eval (nodes t)=0 := by
  rw [bump,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ t,diff⟩) (by simp [nonzero])

omit [Fintype A] in
theorem row_degree (p:ℚ[X]) (nodes:T→ℚ) (u v:Label T A) : (row p nodes u v).natDegree≤p.natDegree := by
  by_cases zero : matrix p u v=0
  · rw [row,zero,sub_zero,map_zero,zero_mul,add_zero,natDegree_C]; exact Nat.zero_le _
  · apply (natDegree_add_le ..).trans
    exact max_le (by rw [natDegree_C]; exact Nat.zero_le _) ((natDegree_C_mul_le ..).trans ((bump_degree ..).trans (short_entry p _ _ zero)))

omit [Fintype A] in
theorem row_restores (p:ℚ[X]) (nodes:T→ℚ) (u v:Label T A) :
    (row p nodes u v).eval 0=if v=u then 1 else 0 := by
  by_cases e:u=v
  · subst v; simp [row,bump_at_zero]
  · simp [row,bump_at_zero,e,Ne.symm e]

theorem row_foreign (p:ℚ[X]) (nodes:T→ℚ) (nonzero:∀t,nodes t≠0) (u:Label T A) (t:T)
    (g:A) (foreign:g≠(u t).2) (x:Label T A→ℚ) (support : ∀v,(v t).1≠g→x v=0)
    (fixed : operator p x=x) : ∑ v,(row p nodes u v).eval (nodes t)*x v=0 := by
  have no (v:Label T A) : matrix p u v*(bump nodes u v).eval (nodes t)*x v=0 := by
    by_cases he : (v t).1=g
    · rw [bump_at_mismatch nodes nonzero u v t (he ▸ foreign)]; ring
    · rw [support v he]; ring
  simp only [row,eval_add,eval_C,eval_mul,add_mul,sub_mul,Finset.sum_sub_distrib,no,
    add_zero,matrix_action,fixed,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,sub_self]

end Paper7.MainLayout

#print axioms Paper7.MainLayout.row_degree
#print axioms Paper7.MainLayout.row_restores
#print axioms Paper7.MainLayout.row_foreign
