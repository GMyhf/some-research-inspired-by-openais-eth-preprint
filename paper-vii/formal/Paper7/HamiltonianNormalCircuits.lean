import Paper7.PortSymbolic
import Paper7.WeightedPortWiring
import Paper7.HamiltonianPorts
import Paper7.GridHamiltonian
import Paper7.ReesCircuit

/-! The Hamiltonian examples are ordinary scalar circuits over the
ground field. Independent arc variables are actual input wires. -/

namespace Paper7.HamiltonianNormalCircuits

open TreeDescent HomogeneousCompilation MvPolynomial PermanentEncoding
open scoped BigOperators Classical

variable {K : Type} [Field K] {N : ℕ} (G : Fin N → Fin N → Bool) (root : Fin N)

noncomputable local instance positionDecidable {V : Type} (F : DefinitionalCNF.CNF V) :
    DecidableEq (CNFCloning.Position F) := fun _ _ => Classical.propDecidable _

abbrev Marker := CNFCloning.Position (HamiltonianPorts.formula G root)
abbrev Arc := Fin N×Fin N

noncomputable def boolean : Circuit K (Marker G root⊕Arc (N:=N)) Unit :=
  .seq (WeightedPortWiring.circuit (HamiltonianPorts.mark G root) (fun e : Edge G => e.val))
    (BooleanPortCircuit.expr (HamiltonianPorts.formula G root)).compile

noncomputable def grid {k : ℕ} (node : Fin k → K) : Circuit K (Marker G root⊕Arc (N:=N)) Unit :=
  .seq (WeightedPortWiring.circuit (HamiltonianPorts.mark G root) (fun e : Edge G => e.val))
    (GridCNFCircuit.circuit (HamiltonianPorts.formula G root) k
      ((GridInterpolation.vanishing node).coeff (k-1)))

theorem boolean_cost : (boolean (K:=K) G root).gates≤
    113*Fintype.card (HamiltonianPorts.Variables G root)+89*(HamiltonianPorts.formula G root).length+1 := by
  have h := HamiltonianPorts.local_arity G root
  simpa only [boolean,Circuit.gates,WeightedPortWiring.cost,zero_add] using
    BooleanPortCircuit.cost (R:=K) (HamiltonianPorts.formula G root) h.1 h.2

theorem grid_cost {k : ℕ} (node : Fin k → K) : (grid G root node).gates≤
    2*Fintype.card (Marker G root)*(k-2).size+
      57*Fintype.card (HamiltonianPorts.Variables G root)+89*(HamiltonianPorts.formula G root).length+1 := by
  have h := HamiltonianPorts.local_arity G root
  simpa only [grid,Circuit.gates,WeightedPortWiring.cost,zero_add] using
    GridCNFCircuit.cost (HamiltonianPorts.formula G root) h.1 h.2 k
      ((GridInterpolation.vanishing node).coeff (k-1))

private theorem map_weights {A B T V : Type} [CommRing A] [CommRing B] [Fintype T] [Fintype V]
    (f : A →+* B) (mark : T → V) (a : T → A) (v : V) (b : Bool) :
    f (WeightedInjection.weights mark a v b)=WeightedInjection.weights mark (fun t => f (a t)) v b := by
  unfold WeightedInjection.weights
  split_ifs <;> simp

theorem input_values :
    (WeightedPortWiring.circuit (R:=K) (E:=Marker G root)
      (HamiltonianPorts.mark G root) (fun e : Edge G => e.val)).evalMap (C.comp C)
      (Sum.elim X (fun j : Arc (N:=N) => C (X j)))=
      Sum.elim (fun z => C (HamiltonianPorts.weights G root (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) z.1 z.2)) X := by
  rw [WeightedPortWiring.value]
  funext a
  cases a with
  | inr e => rfl
  | inl z => exact (map_weights C (HamiltonianPorts.mark G root) (fun e : Edge G => X e.val) z.1 z.2).symm

theorem boolean_polynomial : ReesCircuit.marked (boolean (K:=K) G root)=
    HamiltonianPorts.markerPolynomial G root (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
  unfold ReesCircuit.marked boolean
  change (BooleanPortCircuit.expr (HamiltonianPorts.formula G root)).compile.evalMap (C.comp C) _ ()=_
  rw [input_values]
  exact PortSymbolic.boolean C (HamiltonianPorts.formula G root) (HamiltonianPorts.weights G root X)

theorem grid_polynomial {k : ℕ} (node : Fin k → K) : ReesCircuit.marked (grid G root node)=
    GridHamiltonian.polynomial G root (fun j => C (node j))
      (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
  unfold ReesCircuit.marked grid
  change (GridCNFCircuit.circuit (HamiltonianPorts.formula G root) k _).evalMap (C.comp C) _ ()=_
  rw [input_values]
  exact PortSymbolic.grid C (HamiltonianPorts.formula G root) node (HamiltonianPorts.weights G root X)

theorem boolean_top :
    coeff (BoxTop.exponent 1) (BooleanMultilinear.linearize (ReesCircuit.marked (boolean (K:=K) G root)))=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
  rw [boolean_polynomial]
  exact HamiltonianPorts.coefficient G root X

theorem boolean_degree (e : Marker G root) :
    (ReesCircuit.marked (boolean (K:=K) G root)).degreeOf e≤2 := by
  rw [boolean_polynomial]
  exact HamiltonianPorts.marker_degree G root X e

theorem grid_top {k : ℕ} (node : Fin k → K) (h : NativeProbes.Separated node) (hk : 2≤k) :
    coeff (BoxTop.exponent (k-1))
      (GridInterpolation.remainder (fun j => C (node j)) (ReesCircuit.marked (grid G root node)))=
      HamiltonianPolynomial.polynomial G (X : Arc (N:=N) → MvPolynomial (Arc (N:=N)) K) := by
  rw [grid_polynomial]
  apply GridHamiltonian.coefficient G root _ _ hk X
  intro i j hij
  simpa only [map_sub] using (h i j hij).map (C : K →+* MvPolynomial (Arc (N:=N)) K)

theorem grid_degree {k : ℕ} (node : Fin k → K) (hk : 2≤k) (e : Marker G root) :
    (ReesCircuit.marked (grid G root node)).degreeOf e≤k := by
  rw [grid_polynomial]
  exact GridHamiltonian.degree G root _ hk X e

#print axioms boolean_cost
#print axioms grid_cost
#print axioms boolean_polynomial
#print axioms grid_polynomial
#print axioms boolean_top
#print axioms boolean_degree
#print axioms grid_top
#print axioms grid_degree

end Paper7.HamiltonianNormalCircuits
