import Paper7.FinitePrecisionNumericalPorts
import Paper7.FinitePrecisionGridCoefficient

namespace Paper7.IntegerPorts

open TreeDescent IntegerTerms IntegerGrid IntegerCircuit BinaryPanel WordSimulation
  DefinitionalCNF CNFCloning
open scoped BigOperators Classical

variable {V:Type} [Fintype V] (F:CNF V) (U:V→Bool→ℤ)

theorem evaluated_grid (k:ℕ) (hk:0<k) (z:Position F→ℤ) :
    (GridCNFCircuit.circuit F k (coefficient k)).run (inputs F U z) () =
    MvPolynomial.eval z (GridNetwork.polynomial (node k) (owner F) (CNFPortNetwork.clauseEnd F)
      (WireCopies.table (owner F) U) (CNFPortNetwork.clauseTable F)) := by
  have ht:=GridCNFCircuit.correct F (node k) U
  rw [actual_coefficient k hk] at ht
  exact (evaluates F U _ z).trans (congrArg (MvPolynomial.eval z) ht)

variable [DecidableEq V] (small:∀c∈F,c.length≤3) (rare:∀v,occurrences F v≤3)

include small rare in
theorem grid_size (k h:ℕ) (fit:∀v b,|U v b|≤(2:ℤ)^h) (y:Position F→Fin k) :
    |(GridCNFCircuit.circuit F k (coefficient k)).run (inputs F U (fun e=>node k (y e))) ()|≤
      (2:ℤ)^gridBits F k h := by
  rw [grid_run]
  exact at_output _ (grid_height F U small rare k h fit y)

include small rare in
theorem grid_bits (k h:ℕ) (hk:2≤k) (fit:∀v b,|U v b|≤(2:ℤ)^h) (y:Position F→Fin k) :
    let W:=gridBits F k h+2
    let z:=fun e=>node k (y e)
    let p:=GridCNFCircuit.circuit F k (coefficient k)
    let code:=IntegerCircuit.compile W p
    code.gates≤2+(2*Fintype.card (Position F)*(k-2).size+gridPrice F)*gateBudget W ∧
    (bitWord (fun j=>code.run (words W (inputs F U z)) ((),j))).toInt=
      MvPolynomial.eval z (GridNetwork.polynomial (node k) (owner F) (CNFPortNetwork.clauseEnd F)
        (WireCopies.table (owner F) U) (CNFPortNetwork.clauseTable F)) := by
  let p:Circuit ℤ (BooleanPortCircuit.Input F) Unit:=GridCNFCircuit.circuit F k (coefficient k)
  let W:=gridBits F k h+2
  let z:Position F→ℤ:=fun e=>node k (y e)
  have pc : p.gates≤2*Fintype.card (Position F)*(k-2).size+gridPrice F:=
    by simpa only [p,gridPrice,Nat.add_assoc] using GridCNFCircuit.cost F small rare k (coefficient k)
  have cost':(IntegerCircuit.compile W p).gates≤2+(2*Fintype.card (Position F)*(k-2).size+gridPrice F)*gateBudget W :=
    (IntegerCircuit.cost p).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ pc) _)
  have hb:|p.run (inputs F U z) ()|≤(2:ℤ)^gridBits F k h:=grid_size F U small rare k h fit y
  have out:=IntegerCircuit.signed p (inputs F U z) () (gridBits F k h) hb
  exact ⟨cost',out.trans (evaluated_grid F U k (by omega) z)⟩

#print axioms evaluated_grid
#print axioms grid_bits
end Paper7.IntegerPorts
