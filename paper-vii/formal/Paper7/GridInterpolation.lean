import Paper7.UnivariatePort
import Paper7.RegularGrid
import Paper7.GridDualPair

/-! The actual canonical multivariate grid polynomial and its corner
functional. All grid data enter the displayed finite sums. -/

namespace Paper7.GridInterpolation

open MvPolynomial
open scoped BigOperators Classical

variable {R I : Type*} [CommRing R] {k : ℕ}

noncomputable def vanishing (node : Fin k → R) : Polynomial R :=
  ∏ j,(Polynomial.X-Polynomial.C (node j))

theorem monic (node : Fin k → R) : (vanishing node).Monic :=
  Polynomial.monic_prod_X_sub_C node Finset.univ

theorem vanishing_degree [Nontrivial R] (node : Fin k → R) :
    (vanishing node).natDegree=k := by simp [vanishing]

theorem root (node : Fin k → R) (j : Fin k) : (vanishing node).eval (node j)=0 := by
  simp only [vanishing,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)

theorem basis_degree (node : Fin k → R) (j : Fin k) :
    (NativeProbes.basis node j).natDegree≤k-1 := by
  apply (Polynomial.natDegree_mul_le ..).trans
  simp only [Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  calc
    _≤∑ _i∈Finset.univ.erase j,1 := Finset.sum_le_sum (fun i _ =>
      (Polynomial.natDegree_sub_le ..).trans (max_le Polynomial.natDegree_X_le (by simp)))
    _=_ := by simp

theorem univariate [Nontrivial R] (node : Fin k → R) (h : NativeProbes.Separated node)
    (hk : 0<k) (P : Polynomial R) :
    NativeProbes.interpolate node (fun j => P.eval (node j))=P %ₘ vanishing node := by
  have hn : vanishing node≠1 := by
    intro he
    have hh := congrArg Polynomial.natDegree he
    simp only [vanishing_degree,Polynomial.natDegree_one] at hh
    omega
  apply NativeProbes.injective_evaluation node h
  · exact (NativeProbes.interpolate_degree ..).trans_lt (by omega)
  · simpa only [vanishing_degree] using Polynomial.natDegree_modByMonic_lt P (monic node) hn
  · intro j
    rw [NativeProbes.interpolate_values node _ h]
    exact (Polynomial.eval₂_modByMonic_eq_self_of_root (f:=RingHom.id R)
      (monic node) (root node j)).symm

theorem read_sum [Nontrivial R] (node : Fin k → R) (h : NativeProbes.Separated node)
    (hk : 0<k) (P : Polynomial R) :
    GridDualPair.read (vanishing node) P=
      ∑ j,P.eval (node j)*(NativeProbes.basis node j).coeff (k-1) := by
  rw [GridDualPair.read,vanishing_degree,← univariate node h hk P]
  simp only [NativeProbes.interpolate,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul]

variable [Fintype I] [DecidableEq I]

noncomputable def selector (node : Fin k → R) (u : I → Fin k) : MvPolynomial I R :=
  UnivariatePort.tensor (fun i => NativeProbes.basis node (u i))

omit [DecidableEq I] in
theorem selector_value (node : Fin k → R) (h : NativeProbes.Separated node) (u v : I → Fin k) :
    eval (fun i => node (v i)) (selector node u)=if u=v then 1 else 0 := by
  simp only [selector,UnivariatePort.tensor_value,NativeProbes.eval_basis node h]
  by_cases he : u=v
  · subst v; simp
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem selector_degree (node : Fin k → R) (u : I → Fin k) (i : I) :
    (selector node u).degreeOf i≤k-1 :=
  (UnivariatePort.tensor_degree _ i).trans (basis_degree node (u i))

noncomputable def interpolate (node : Fin k → R) (data : (I → Fin k) → R) : MvPolynomial I R :=
  ∑ u,C (data u)*selector node u

theorem value (node : Fin k → R) (h : NativeProbes.Separated node)
    (data : (I → Fin k) → R) (v : I → Fin k) :
    eval (fun i => node (v i)) (interpolate node data)=data v := by
  simp only [interpolate,map_sum,map_mul,eval_C,selector_value node h]
  simp

theorem degree (node : Fin k → R) (data : (I → Fin k) → R) (i : I) :
    (interpolate node data).degreeOf i≤k-1 := by
  apply (degreeOf_sum_le i Finset.univ _).trans
  apply Finset.sup_le
  intro u _
  exact (degreeOf_C_mul_le ..).trans (selector_degree node u i)

theorem top (node : Fin k → R) (data : (I → Fin k) → R) :
    coeff (BoxTop.exponent (k-1)) (interpolate node data)=
      ∑ u,data u*∏ i,(NativeProbes.basis node (u i)).coeff (k-1) := by
  simp only [interpolate,coeff_sum,coeff_C_mul]
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg (data u*·) (UnivariatePort.tensor_top _ _ (fun i => basis_degree node (u i)))

noncomputable def remainder (node : Fin k → R) (P : MvPolynomial I R) : MvPolynomial I R :=
  interpolate node (fun u => eval (fun i => node (u i)) P)

theorem tensor_read [Nontrivial R] (node : Fin k → R) (h : NativeProbes.Separated node)
    (hk : 0<k) (p : I → Polynomial R) :
    coeff (BoxTop.exponent (k-1)) (remainder node (UnivariatePort.tensor p))=
      ∏ i,GridDualPair.read (vanishing node) (p i) := by
  rw [remainder,top]
  simp only [UnivariatePort.tensor_value,← Finset.prod_mul_distrib]
  simp_rw [read_sum node h hk]
  exact (Fintype.prod_sum (fun (i : I) (j : Fin k) =>
    (p i).eval (node j)*(NativeProbes.basis node j).coeff (k-1))).symm

#print axioms univariate
#print axioms read_sum
#print axioms value
#print axioms degree
#print axioms top
#print axioms tensor_read

end Paper7.GridInterpolation
