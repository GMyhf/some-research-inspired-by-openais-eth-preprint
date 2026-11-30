import Paper7.NormalFormReduction
import Paper7.HamiltonianMultilinear

set_option maxHeartbeats 1200000

namespace Paper7.JointNormalReduction

open TreeDescent MvPolynomial BalancedFactors EuclideanCuts HamiltonianNormalCircuits

variable {K : Type} [Field K] {N : ℕ} (G : Fin N → Fin N → Bool) (root : Fin N)

noncomputable local instance positionDecidable {V : Type} (F : DefinitionalCNF.CNF V) :
    DecidableEq (CNFCloning.Position F) := fun _ _ => Classical.propDecidable _

noncomputable def target : MvPolynomial (Marker G root) (MvPolynomial (Arc (N:=N)) K) :=
  BooleanJoint.joint (ReesCircuit.marked (boolean (K:=K) G root))

theorem coefficient : coeff (BoxTop.exponent 1) (target (K:=K) G root)=
    HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
  rw [target,BooleanJoint.joint_coefficient,boolean_top]
  exact @BooleanMultilinear.fixed (Arc (N:=N)) K _
    (fun a b => Classical.propDecidable (a=b)) _ _ (HamiltonianMultilinear.degree (R:=K) G)

theorem exact (c : Circuit K (Marker G root⊕Arc (N:=N)) Unit)
    (hc : ReesCircuit.marked c=target G root) :
    (MarkerExtraction.extract c (Fintype.card (Marker G root))).evalMap C X ()=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) ∧
    (MarkerExtraction.extract c (Fintype.card (Marker G root))).gates≤
      2*(Fintype.card (Marker G root)+1)^2*c.gates := by
  have hd : ∀ e,(ReesCircuit.marked c).degreeOf e≤1 := by
    rw [hc]
    exact BooleanJoint.marker_degree _
  refine ⟨?_,MarkerExtraction.cost _ _⟩
  have hh := MarkerExtraction.corner c 1 hd
  rw [Nat.mul_one,hc] at hh
  exact hh.trans (coefficient G root)

theorem border [Infinite K] (c : Circuit K (Marker G root⊕Arc (N:=N)) Unit)
    (hc : ReesCircuit.marked c=target G root) :
    Border (binaryOutputs (Arc (N:=N)) K N (c.gates+1))
      (coefficients N (HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K))) := by
  have hd : ∀ e,(ReesCircuit.marked c).degreeOf e≤1 := by
    rw [hc]
    exact BooleanJoint.marker_degree _
  have he : coeff (BoxTop.exponent 1) (ReesCircuit.marked c)=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
    rw [hc]; exact coefficient G root
  simpa only [he] using ReesCircuit.corner_border c 1 N hd

#print axioms coefficient
#print axioms exact
#print axioms border

end Paper7.JointNormalReduction
