import Paper7.GridWeightDegree
import Paper7.HamiltonianNormalCircuits

namespace Paper7.HamiltonianWeightDegree

open MvPolynomial HamiltonianNormalCircuits
open scoped Classical

variable {K : Type} [Field K] {N : ℕ} (G : Fin N → Fin N → Bool) (root : Fin N)

theorem boolean (e : Arc (N:=N)) :
    ((commAlgEquiv K (Marker G root) (Arc (N:=N)))
      (ReesCircuit.marked (HamiltonianNormalCircuits.boolean (K:=K) G root))).degreeOf e≤1 := by
  rw [boolean_polynomial]
  exact PortWeightDegree.boolean (HamiltonianPorts.formula G root) (HamiltonianPorts.mark G root)
    (fun e : PermanentEncoding.Edge G => e.val) Subtype.val_injective e

theorem grid {k : ℕ} (node : Fin k → K) (e : Arc (N:=N)) :
    ((commAlgEquiv K (Marker G root) (Arc (N:=N)))
      (ReesCircuit.marked (HamiltonianNormalCircuits.grid G root node))).degreeOf e≤1 := by
  rw [grid_polynomial]
  exact GridWeightDegree.grid (HamiltonianPorts.formula G root) node (HamiltonianPorts.mark G root)
    (fun e : PermanentEncoding.Edge G => e.val) Subtype.val_injective e

#print axioms boolean
#print axioms grid

end Paper7.HamiltonianWeightDegree
