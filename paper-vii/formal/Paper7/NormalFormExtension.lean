import Paper7.NormalFormReduction
import Paper7.JointNormalReduction
import Paper7.MarkerAlgebraicClosure

set_option maxHeartbeats 1600000

namespace Paper7.NormalFormExtension

open TreeDescent MvPolynomial HamiltonianNormalCircuits NormalFormReduction
open BalancedFactors EuclideanCuts
open scoped Classical

variable {K L : Type} [Field K] [Field L] {N : ℕ}
  (G : Fin N → Fin N → Bool) (root : Fin N)

noncomputable local instance positionDecidable {V : Type} (F : DefinitionalCNF.CNF V) :
    DecidableEq (CNFCloning.Position F) := fun _ _ => Classical.propDecidable _

theorem hamiltonian_map (f : K →+* L) :
    map f (HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K))=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) L) := by
  simp only [HamiltonianPolynomial.polynomial,map_sum,map_prod,map_X]

theorem boolean (c : Circuit K (Marker G root⊕Arc (N:=N)) Unit)
    (hc : ReesCircuit.marked c=booleanTarget G root) :
    Border (binaryOutputs (Arc (N:=N)) (AlgebraicClosure K) N (c.gates+1))
      (coefficients N (HamiltonianPolynomial.polynomial G
        (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) (AlgebraicClosure K)))) := by
  have hd : ∀ e,(ReesCircuit.marked c).degreeOf e≤1 := by
    rw [hc]
    exact BooleanMultilinear.linearize_degree _
  have he : coeff (BoxTop.exponent 1) (ReesCircuit.marked c)=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
    rw [hc]
    exact boolean_top G root
  have h := MarkerExtension.algebraic_closure c 1 N hd
  simpa only [he,hamiltonian_map] using h

theorem grid {k : ℕ} (node : Fin k → K) (hn : NativeProbes.Separated node) (hk : 2≤k)
    (c : Circuit K (Marker G root⊕Arc (N:=N)) Unit)
    (hc : ReesCircuit.marked c=gridTarget G root node) :
    Border (binaryOutputs (Arc (N:=N)) (AlgebraicClosure K) N (c.gates+1))
      (coefficients N (HamiltonianPolynomial.polynomial G
        (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) (AlgebraicClosure K)))) := by
  have hd : ∀ e,(ReesCircuit.marked c).degreeOf e≤k-1 := by
    rw [hc]
    exact GridInterpolation.degree _ _
  have he : coeff (BoxTop.exponent (k-1)) (ReesCircuit.marked c)=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
    rw [hc]
    exact grid_top G root node hn hk
  have h := MarkerExtension.algebraic_closure c (k-1) N hd
  simpa only [he,hamiltonian_map] using h

#print axioms hamiltonian_map
#print axioms boolean
#print axioms grid

end Paper7.NormalFormExtension
