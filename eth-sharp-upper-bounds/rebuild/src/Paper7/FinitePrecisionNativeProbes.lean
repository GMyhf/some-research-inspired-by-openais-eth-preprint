import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Paper7.FinitePrecisionWord

/-! Interpolation of an actual numerical probe list at its own finite
precision. Pairwise unit differences suffice over arbitrary commutative
rings, including the original unramified finite quotient. -/

namespace Paper7.NativeProbes

open Polynomial Matrix
open scoped Polynomial BigOperators

variable {R:Type*} [CommRing R] {n:ℕ}

def Separated (node:Fin n→R) := ∀i j,i≠j→IsUnit (node i-node j)

theorem separated_of_residues [IsLocalRing R] (node:Fin n→R)
    (h:Function.Injective (fun i=>IsLocalRing.residue R (node i))) : Separated node := by
  intro i j hij
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_sub,sub_ne_zero]
  exact fun e=>hij (h e)

private theorem product_unit {A:Type*} (s:Finset A) (f:A→R) (h:∀i∈s,IsUnit (f i)) :
    IsUnit (∏i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun k hk=>h k (Finset.mem_insert_of_mem hk)))

theorem vandermonde_unit (node:Fin n→R) (h:Separated node) : IsUnit (vandermonde node).det := by
  rw [det_vandermonde]
  apply product_unit
  intro i _
  apply product_unit
  intro j hj
  exact h j i (Finset.mem_Ioi.mp hj).ne'

theorem evaluate_vector (node:Fin n→R) (P:R[X]) (hp:P.natDegree<n) :
    (vandermonde node).mulVec (fun j=>P.coeff j)=(fun i=>P.eval (node i)) := by
  funext i
  rw [eval_eq_sum_range' hp,←Fin.sum_univ_eq_sum_range]
  simp only [mulVec,dotProduct,vandermonde_apply,mul_comm]

theorem injective_evaluation (node:Fin n→R) (h:Separated node) (P Q:R[X])
    (hp:P.natDegree<n) (hq:Q.natDegree<n) (same:∀i,P.eval (node i)=Q.eval (node i)) : P=Q := by
  have he: (vandermonde node).mulVec (fun j=>P.coeff j)=(vandermonde node).mulVec (fun j=>Q.coeff j) := by
    rw [evaluate_vector _ _ hp,evaluate_vector _ _ hq];exact funext same
  have hh:=congrArg (fun v=>(vandermonde node)⁻¹.mulVec v) he
  simp only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (vandermonde_unit node h),Matrix.one_mulVec] at hh
  ext k
  by_cases hk:k<n
  · exact congrFun hh ⟨k,hk⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega: P.natDegree<k),coeff_eq_zero_of_natDegree_lt (by omega: Q.natDegree<k)]

def den (node:Fin n→R) (i:Fin n) := ∏ j∈Finset.univ.erase i,(node i-node j)

noncomputable def basis (node:Fin n→R) (i:Fin n) : R[X] :=
  C (Ring.inverse (den node i)) * ∏j∈Finset.univ.erase i,(X-C (node j))

noncomputable def interpolate (node data:Fin n→R) : R[X] :=
  ∑i,C (data i)*basis node i

theorem eval_basis (node:Fin n→R) (h:Separated node) (i j:Fin n) :
    (basis node i).eval (node j)=if i=j then 1 else 0 := by
  rw [basis,eval_mul,eval_C,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  by_cases he:i=j
  · subst j;rw [if_pos rfl]
    exact Ring.inverse_mul_cancel _ (product_unit _ _ (fun k hk=>h i k (Ne.symm (Finset.mem_erase.mp hk).1)))
  · rw [if_neg he]
    have hz : ∏k∈Finset.univ.erase i,(node j-node k)=0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm he,Finset.mem_univ _⟩) (sub_self _)
    rw [hz,mul_zero]

theorem interpolate_values (node data:Fin n→R) (h:Separated node) (j:Fin n) :
    (interpolate node data).eval (node j)=data j := by
  simp [interpolate,eval_finset_sum,eval_basis node h,mul_ite]

theorem interpolate_degree (node data:Fin n→R) :
    (interpolate node data).natDegree≤n-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_mul_le ..).trans
  simp only [natDegree_C,zero_add]
  unfold basis
  apply (natDegree_mul_le ..).trans
  simp only [natDegree_C,zero_add]
  apply (natDegree_prod_le ..).trans
  calc
    _≤∑_k∈Finset.univ.erase i,1 := Finset.sum_le_sum (fun k _=>(natDegree_sub_le ..).trans (max_le natDegree_X_le (by simp)))
    _=_ := by simp

theorem interpolate_exact (node:Fin n→R) (h:Separated node) (P:R[X]) (hp:P.natDegree<n) :
    interpolate node (fun i=>P.eval (node i))=P := by
  apply injective_evaluation node h
  · exact (interpolate_degree ..).trans_lt (by omega)
  · exact hp
  · exact interpolate_values node _ h

noncomputable def retain (node data:Fin n→R) (q:ℕ) : Fin q→R :=
  fun k=>(interpolate node data).coeff k

theorem retain_correct (node:Fin n→R) (h:Separated node) (P:R[X]) (hp:P.natDegree<n) (q:ℕ) :
    retain node (fun i=>P.eval (node i)) q=(fun k:Fin q=>P.coeff k) := by
  funext k;rw [retain,interpolate_exact node h P hp]

#print axioms separated_of_residues
#print axioms injective_evaluation
#print axioms interpolate_exact
#print axioms retain_correct

end Paper7.NativeProbes
