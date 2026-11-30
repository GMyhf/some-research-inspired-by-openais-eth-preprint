import Paper7.BalancedPorts
import Paper7.FormulaSubstitution
import Paper7.HamiltonianNormalCircuits

namespace Paper7.NormalFormFormulas

open TreeDescent FiniteArithmetic HomogeneousCompilation BalancedProduct FormulaSubstitution
open HamiltonianNormalCircuits PermanentEncoding
open scoped BigOperators Classical

variable {K S : Type} [CommRing S] {N : ℕ}
  (G : Fin N → Fin N → Bool) (root : Fin N)

noncomputable def wires [CommRing K] : BooleanPortCircuit.Input (HamiltonianPorts.formula G root) →
    Wire K (Marker G root⊕Arc (N:=N)) :=
  Sum.elim (fun z => WeightedPortWiring.wire (HamiltonianPorts.mark G root)
    (fun e : Edge G => e.val) z.1 z.2) (fun e => .inl (.inl e))

noncomputable def boolean [CommRing K] : Expr K (Marker G root⊕Arc (N:=N)) :=
  replace (wire (wires G root)) (BalancedPorts.boolean (HamiltonianPorts.formula G root))

theorem boolean_value [Field K] (q : K →+* S) (x : Marker G root⊕Arc (N:=N) → S) :
    (boolean G root).evalMap q x=(HamiltonianNormalCircuits.boolean G root).evalMap q x () := by
  rw [boolean,FormulaSubstitution.value,BalancedPorts.boolean_value]
  simp only [HamiltonianNormalCircuits.boolean,Circuit.evalMap,expr_compile]
  rfl

theorem boolean_size [CommRing K] : (boolean (K:=K) G root).ops+1≤
    226*(Fintype.card (HamiltonianPorts.Variables G root)+(HamiltonianPorts.formula G root).length+1) := by
  rw [boolean,wire_cost]
  exact BalancedPorts.boolean_size _ (HamiltonianPorts.local_arity G root).1
    (HamiltonianPorts.local_arity G root).2

theorem boolean_depth [CommRing K] : depth (boolean (K:=K) G root)≤
    Nat.clog 2 (Fintype.card (HamiltonianPorts.Variables G root)+(HamiltonianPorts.formula G root).length)+112 := by
  rw [boolean,wire_depth]
  exact BalancedPorts.boolean_depth _ (HamiltonianPorts.local_arity G root).1
    (HamiltonianPorts.local_arity G root).2

variable {V : Type} (F : DefinitionalCNF.CNF V)

noncomputable def powerExpr [CommRing K] (k : ℕ) (e : CNFCloning.Position F) : Expr K (GridCNFCircuit.Input F) :=
  finiteProd (fun _ : Fin k => Expr.atom (.inl (.inr e)))

theorem power_value [CommRing K] (q : K →+* S) (x : GridCNFCircuit.Input F → S) (k : ℕ) (e : CNFCloning.Position F) :
    (powerExpr F k e).evalMap q x=(x (.inr e))^k := by
  simp [powerExpr,MainScalar.finiteProd_map,Expr.evalMap,Wire.evalMap]

theorem power_cost [CommRing K] (k : ℕ) (e : CNFCloning.Position F) : (powerExpr (K:=K) F k e).ops=k := by
  simp [powerExpr,finiteProd_ops,Expr.ops]

noncomputable def expand [CommRing K] (k : ℕ) : GridCNFCircuit.Augmented F → Expr K (GridCNFCircuit.Input F) :=
  Sum.elim (fun i => .atom (.inl i)) (powerExpr F (k-2))

theorem expand_cost [CommRing K] (k : ℕ) (i : GridCNFCircuit.Augmented F) : (expand (K:=K) F k i).ops≤k-2 := by
  cases i with
  | inl i => exact Nat.zero_le _
  | inr e => exact (power_cost F (k-2) e).le

noncomputable def grid [CommRing K] (k : ℕ) (c : K) : Expr K (Marker G root⊕Arc (N:=N)) :=
  replace (wire (wires G root))
    (replace (expand (HamiltonianPorts.formula G root) k)
      (BalancedPorts.grid (HamiltonianPorts.formula G root) c))

theorem grid_value [Field K] {k : ℕ} (node : Fin k → K) (q : K →+* S)
    (x : Marker G root⊕Arc (N:=N) → S) :
    (grid G root k ((GridInterpolation.vanishing node).coeff (k-1))).evalMap q x=
      (HamiltonianNormalCircuits.grid G root node).evalMap q x () := by
  rw [grid,FormulaSubstitution.value,FormulaSubstitution.value,BalancedPorts.grid_value]
  simp only [HamiltonianNormalCircuits.grid,GridCNFCircuit.circuit,Circuit.evalMap,expr_compile]
  apply congrArg (fun y => (GridCNFCircuit.expr (HamiltonianPorts.formula G root)
    ((GridInterpolation.vanishing node).coeff (k-1))).evalMap q y)
  funext a
  cases a with
  | inl i => rfl
  | inr e =>
    simp only [expand,Sum.elim_inr,power_value,PowerCircuit.all_value]
    rfl

theorem grid_size [CommRing K] (k : ℕ) (hk : 2≤k) (c : K) : (grid G root k c).ops+1≤
    178*(Fintype.card (HamiltonianPorts.Variables G root)+(HamiltonianPorts.formula G root).length+1)*(k-1) := by
  rw [grid,wire_cost]
  have h := FormulaSubstitution.cost (expand (K:=K) (HamiltonianPorts.formula G root) k)
    (BalancedPorts.grid (HamiltonianPorts.formula G root) c) (k-2) (expand_cost _ k)
  have hb := BalancedPorts.grid_size (HamiltonianPorts.formula G root)
    (HamiltonianPorts.local_arity G root).1 (HamiltonianPorts.local_arity G root).2 c
  have he : k-2+1=k-1 := by omega
  exact h.trans (by rw [he]; exact Nat.mul_le_mul_right (k-1) hb)

#print axioms boolean_value
#print axioms boolean_size
#print axioms boolean_depth
#print axioms grid_value
#print axioms grid_size

end Paper7.NormalFormFormulas
