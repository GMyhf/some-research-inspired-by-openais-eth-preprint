import Paper7.RegularPortSeries
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.NormNum

namespace Paper7.RegularPortIdeals

open scoped BigOperators
open PowerSeries

variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]

theorem marked_ideal (c : (J → Bool) → R) (port : J → Bool → PowerSeries R)
    (ideal : J → Ideal (PowerSeries R)) (hp : ∀ j b, port j b∈ideal j) :
    RegularPortSeries.marked c port∈∏ j, ideal j := by
  unfold RegularPortSeries.marked
  apply Submodule.sum_mem
  intro z _
  exact Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod (fun j _ => hp j (z j)))

omit [Fintype J] [DecidableEq J] in
theorem block_factorization (A B L M : PowerSeries R) :
    A*L+B*M∈Ideal.span ({A,B} : Set (PowerSeries R)) := by
  apply Ideal.add_mem
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

/-- Correct first-order data allow higher-order terms. Thus the first-order
certificate cannot be replaced by a claim of exact equality on scaled rays. -/
theorem nonlinear_port :
    coeff 0 ((X : PowerSeries ℚ)+X^2)=0 ∧
    coeff 1 ((X : PowerSeries ℚ)+X^2)=1 ∧
    coeff 2 ((X : PowerSeries ℚ)+X^2)=1 ∧
    Polynomial.eval (1:ℚ) ((Polynomial.X : Polynomial ℚ)+Polynomial.X^2)≠1 := by
  norm_num [coeff_X,coeff_X_pow]

#print axioms marked_ideal
#print axioms block_factorization
#print axioms nonlinear_port

end Paper7.RegularPortIdeals
