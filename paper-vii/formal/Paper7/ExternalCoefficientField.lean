import Paper7.AlgebraEuclideanNetwork
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Extend an affine coefficient locus to any field extension by testing
the coefficients of an upstairs polynomial against base-field dual vectors. -/

noncomputable section

namespace Paper7.BalancedFactors.ScalarExtension

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators Classical

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def coordinate {G : Type*} (φ : Module.Dual K L) (p : MvPolynomial G L) : MvPolynomial G K :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

theorem coordinate_eval {G : Type*} (φ : Module.Dual K L) (p : MvPolynomial G L) (x : G → K) :
    eval x (coordinate φ p) = φ (eval (algebraMap K L ∘ x) p) := by
  have mono (m : G →₀ ℕ) (a : L) : eval x (monomial m (φ a)) =
      φ (eval (algebraMap K L ∘ x) (monomial m a)) := by
    rw [eval_monomial,eval_monomial]
    have product : (m.prod fun i e => (algebraMap K L (x i))^e) =
        algebraMap K L (m.prod fun i e => (x i)^e) := by simp [Finsupp.prod]
    change _ = φ (a * (m.prod fun i e => (algebraMap K L (x i))^e))
    rw [product,mul_comm a,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  conv_rhs => rw [p.as_sum]
  simp only [coordinate,map_sum,mono]

/-- Arbitrary coefficients of a separating polynomial upstairs are tested
by all base-field linear functionals, without an assumption on its degree
or the dimension of the extension. -/
theorem border {G : Type*} (S : Set (G → K)) (T : G → K) (h : Border S T) :
    Border ((fun x => algebraMap K L ∘ x) '' S) (algebraMap K L ∘ T) := by
  intro p vanishes
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  rw [← coordinate_eval]
  apply h
  intro x hx
  rw [coordinate_eval,vanishes _ ⟨x,hx,rfl⟩,map_zero]

#print axioms coordinate_eval
#print axioms border

end Paper7.BalancedFactors.ScalarExtension
