import Paper7.HamiltonianNormalCircuits
import Paper7.MarkerExtraction

set_option maxHeartbeats 1600000

namespace Paper7.NormalFormReduction

open TreeDescent MvPolynomial BalancedFactors EuclideanCuts HamiltonianNormalCircuits

variable {K : Type} [Field K] {N : ℕ} (G : Fin N → Fin N → Bool) (root : Fin N)

noncomputable local instance positionDecidable {V : Type} (F : DefinitionalCNF.CNF V) :
    DecidableEq (CNFCloning.Position F) := fun _ _ => Classical.propDecidable _

noncomputable def booleanTarget : MvPolynomial (Marker G root) (MvPolynomial (Arc (N:=N)) K) :=
  BooleanMultilinear.linearize (ReesCircuit.marked (boolean (K:=K) G root))

noncomputable def gridTarget {k : ℕ} (node : Fin k → K) :
    MvPolynomial (Marker G root) (MvPolynomial (Arc (N:=N)) K) :=
  GridInterpolation.remainder (fun j => C (node j)) (ReesCircuit.marked (grid G root node))

theorem boolean_exact (c : Circuit K (Marker G root⊕Arc (N:=N)) Unit)
    (hc : ReesCircuit.marked c=booleanTarget G root) :
    (MarkerExtraction.extract c (Fintype.card (Marker G root))).evalMap C X ()=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) ∧
    (MarkerExtraction.extract c (Fintype.card (Marker G root))).gates≤
      2*(Fintype.card (Marker G root)+1)^2*c.gates := by
  have hd : ∀ e,(ReesCircuit.marked c).degreeOf e≤1 := by
    rw [hc]
    exact BooleanMultilinear.linearize_degree _
  refine ⟨?_,MarkerExtraction.cost _ _⟩
  have hh := MarkerExtraction.corner c 1 hd
  rw [Nat.mul_one,hc] at hh
  exact hh.trans (boolean_top G root)

theorem grid_exact {k : ℕ} (node : Fin k → K) (h : NativeProbes.Separated node) (hk : 2≤k)
    (c : Circuit K (Marker G root⊕Arc (N:=N)) Unit)
    (hc : ReesCircuit.marked c=gridTarget G root node) :
    (MarkerExtraction.extract c (Fintype.card (Marker G root)*(k-1))).evalMap C X ()=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) ∧
    (MarkerExtraction.extract c (Fintype.card (Marker G root)*(k-1))).gates≤
      2*(Fintype.card (Marker G root)*(k-1)+1)^2*c.gates := by
  have hd : ∀ e,(ReesCircuit.marked c).degreeOf e≤k-1 := by
    rw [hc]
    exact GridInterpolation.degree _ _
  refine ⟨?_,MarkerExtraction.cost _ _⟩
  have hh := MarkerExtraction.corner c (k-1) hd
  rw [hc] at hh
  exact hh.trans (grid_top G root node h hk)

theorem boolean_border [Infinite K] (c : Circuit K (Marker G root⊕Arc (N:=N)) Unit)
    (hc : ReesCircuit.marked c=booleanTarget G root) :
    Border (binaryOutputs (Arc (N:=N)) K N (c.gates+1))
      (coefficients N (HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K))) := by
  have hd : ∀ e,(ReesCircuit.marked c).degreeOf e≤1 := by
    rw [hc]
    exact BooleanMultilinear.linearize_degree _
  have he : coeff (BoxTop.exponent 1) (ReesCircuit.marked c)=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
    rw [hc]; exact boolean_top G root
  simpa only [he] using ReesCircuit.corner_border c 1 N hd

theorem grid_border [Infinite K] {k : ℕ} (node : Fin k → K) (h : NativeProbes.Separated node) (hk : 2≤k)
    (c : Circuit K (Marker G root⊕Arc (N:=N)) Unit)
    (hc : ReesCircuit.marked c=gridTarget G root node) :
    Border (binaryOutputs (Arc (N:=N)) K N (c.gates+1))
      (coefficients N (HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K))) := by
  have hd : ∀ e,(ReesCircuit.marked c).degreeOf e≤k-1 := by
    rw [hc]
    exact GridInterpolation.degree _ _
  have he : coeff (BoxTop.exponent (k-1)) (ReesCircuit.marked c)=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
    rw [hc]; exact grid_top G root node h hk
  simpa only [he] using ReesCircuit.corner_border c (k-1) N hd

#print axioms boolean_exact
#print axioms grid_exact
#print axioms boolean_border
#print axioms grid_border

end Paper7.NormalFormReduction
