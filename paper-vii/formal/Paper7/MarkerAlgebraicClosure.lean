import Paper7.MarkerExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace Paper7.MarkerExtension

open TreeDescent MvPolynomial BalancedFactors EuclideanCuts

variable {I J K : Type} [Fintype I] [Field K]

theorem algebraic_closure (c : Circuit K (I⊕J) Unit) (k d : ℕ)
    (h : ∀ i,(ReesCircuit.marked c).degreeOf i≤k) :
    Border (binaryOutputs J (AlgebraicClosure K) d (c.gates+1))
      (coefficients d (map (algebraMap K (AlgebraicClosure K))
        (coeff (BoxTop.exponent k) (ReesCircuit.marked c)))) :=
  corner (algebraMap K (AlgebraicClosure K)) c k d h

#print axioms algebraic_closure

end Paper7.MarkerExtension
