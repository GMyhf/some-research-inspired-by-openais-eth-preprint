import Paper7.PortBasechange

namespace Paper7.PortSymbolic

open TreeDescent FiniteArithmetic HomogeneousCompilation
open scoped BigOperators Classical

variable {R S V : Type} [CommRing R] [CommRing S] [Fintype V]

theorem boolean (f : R →+* S) (F : DefinitionalCNF.CNF V) (U : V → Bool → S) :
    (BooleanPortCircuit.expr (R:=R) F).compile.evalMap (MvPolynomial.C.comp f)
      (Sum.elim (fun z : V×Bool => MvPolynomial.C (U z.1 z.2)) MvPolynomial.X) ()=
      CNFPortNetwork.polynomial F U := by
  rw [expr_compile,← CircuitBasechange.expression f MvPolynomial.C,
    PortBasechange.boolean_expr,← expr_compile]
  exact BooleanPortCircuit.correct F U

omit [Fintype V] in
theorem power_map (f : R →+* S) (k : ℕ) :
    circuitMap f (PowerCircuit.power k)=PowerCircuit.power k := by
  induction k using Nat.binaryRec' with
  | zero => simp [PowerCircuit.power,circuitMap,wireMap]
  | bit b k h ih =>
    rw [PowerCircuit.power,Nat.binaryRec'_eq b k h]
    change circuitMap f (Circuit.seq (Circuit.par (.wiring (fun i => .inl i))
      (PowerCircuit.power (R:=R) k)) (PowerCircuit.step b))=_
    simp only [circuitMap,ih]
    cases b <;> simp [PowerCircuit.step,PowerCircuit.square,circuitMap,wireMap,PowerCircuit.power,Nat.binaryRec'_eq _ _ h]

theorem grid_map (f : R →+* S) (F : DefinitionalCNF.CNF V) (k : ℕ) (c : R) :
    circuitMap f (GridCNFCircuit.circuit F k c)=GridCNFCircuit.circuit F k (f c) := by
  simp only [GridCNFCircuit.circuit,circuitMap,PowerCircuit.all,power_map,
    exprMap_compile,PortBasechange.grid_expr,wireMap,Sum.map_inl,Function.id_def]

omit [Fintype V] in
theorem vanishing_map {k : ℕ} (f : R →+* S) (node : Fin k → R) :
    Polynomial.map f (GridInterpolation.vanishing node)=GridInterpolation.vanishing (fun j => f (node j)) := by
  simp only [GridInterpolation.vanishing,Polynomial.map_prod,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]

theorem grid [Nontrivial S] (f : R →+* S) (F : DefinitionalCNF.CNF V) {k : ℕ}
    (node : Fin k → R) (U : V → Bool → S) :
    (GridCNFCircuit.circuit (R:=R) F k ((GridInterpolation.vanishing node).coeff (k-1))).evalMap
      (MvPolynomial.C.comp f)
      (Sum.elim (fun z : V×Bool => MvPolynomial.C (U z.1 z.2)) MvPolynomial.X) ()=
      GridNetwork.polynomial (fun j => f (node j)) (CNFCloning.owner F) (CNFPortNetwork.clauseEnd F)
        (WireCopies.table (CNFCloning.owner F) U) (CNFPortNetwork.clauseTable F) := by
  rw [← CircuitBasechange.circuit f MvPolynomial.C,grid_map]
  have hc : f ((GridInterpolation.vanishing node).coeff (k-1))=
      (GridInterpolation.vanishing (fun j => f (node j))).coeff (k-1) := by
    rw [← vanishing_map f node,Polynomial.coeff_map]
  rw [hc]
  exact GridCNFCircuit.correct F _ U

#print axioms boolean
#print axioms power_map
#print axioms grid_map
#print axioms grid

end Paper7.PortSymbolic
