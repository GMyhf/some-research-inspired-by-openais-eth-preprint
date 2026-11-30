import Paper7.WilliamsIKWExtension
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! The multilinear extension is a globally list-recoverable code when the
decoder may nondeterministically guess a whole Boolean truth table. -/
noncomputable section
namespace Paper7.WilliamsIKW.Extension
open scoped BigOperators
open Finset
variable {F:Type} [Field F]
abbrev Table (m:ℕ):=(Fin m→Bool)→Bool
def polys (f:Table m):MvPolynomial (Fin m) F:=value f (fun j=>MvPolynomial.X j)
theorem eval_polys (f:Table m) (z:Fin m→F):MvPolynomial.eval z (polys f)=value f z:=by
  exact (mapped (MvPolynomial.eval z) f _).trans (congrArg (value f) (funext fun j=>MvPolynomial.eval_X j))
theorem sub_degree {σ:Type} (p q:MvPolynomial σ F):(p-q).totalDegree≤max p.totalDegree q.totalDegree:=by
  have small:(-q).totalDegree≤q.totalDegree:=by simp
  rw [sub_eq_add_neg];exact (MvPolynomial.totalDegree_add ..).trans (max_le_max le_rfl small)
theorem total_degree (f:Table m):(polys (F:=F) f).totalDegree≤m:=by
  classical
  unfold polys value
  apply MvPolynomial.totalDegree_finsetSum_le;intro v _
  split
  · apply (MvPolynomial.totalDegree_finset_prod ..).trans
    calc ∑j:Fin m,(factor (v j) (MvPolynomial.X j:MvPolynomial (Fin m) F)).totalDegree≤∑_j:Fin m,1:=by
           apply Finset.sum_le_sum;intro j _;cases v j <;>simp only [factor,Bool.false_eq_true,if_false,ite_true]
           · exact (sub_degree 1 (MvPolynomial.X j)).trans (by simp)
           · simp
         _=m:=by simp
  · simp
theorem polys_injective (F:Type) [Field F]:Function.Injective (polys (m:=m) (F:=F)):=by
  intro f g equal;funext x
  have same:=congrArg (MvPolynomial.eval (fun j=>digit (R:=F) (x j))) equal
  simp only [eval_polys,cube] at same
  cases a:f x <;>cases b:g x <;>simp_all [digit]
def agreements [Fintype F] (f g:Table m):Finset (Fin m→F):=by
  classical exact Finset.univ.filter (fun z=>value f z=value g z)
theorem global_distance [Fintype F] (f g:Table m) (ne:f≠g):
    (agreements (F:=F) f g).card*Fintype.card F≤m*(Fintype.card F)^m:=by
  classical
  let p:=polys (F:=F) f-polys (F:=F) g
  have nz:p≠0:=sub_ne_zero.mpr (fun e=>ne (polys_injective F e))
  have bound:p.totalDegree≤m:=(sub_degree ..).trans (max_le (total_degree f) (total_degree g))
  have sz:=MvPolynomial.schwartz_zippel_totalDegree nz (Finset.univ:Finset F)
  simp only [Fintype.piFinset_univ,Finset.card_univ] at sz
  have dom:0<(Fintype.card F:ℚ≥0):=by exact_mod_cast Fintype.card_pos
  have fit: (Finset.univ.filter (fun z=>MvPolynomial.eval z p=0))=agreements (F:=F) f g:=by
    ext z;simp [agreements,p,map_sub,eval_polys,sub_eq_zero]
  rw [fit] at sz
  have result:((agreements (F:=F) f g).card:ℚ≥0)*Fintype.card F≤
      (m:ℚ≥0)*(Fintype.card F:ℚ≥0)^m:=by
    have first:=(div_le_div_iff₀ (pow_pos dom m) dom).mp sz
    exact first.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity))
  exact_mod_cast result
end Paper7.WilliamsIKW.Extension
#print axioms Paper7.WilliamsIKW.Extension.global_distance
