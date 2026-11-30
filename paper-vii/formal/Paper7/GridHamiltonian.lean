import Paper7.HamiltonianPorts
import Paper7.GridNetworkDegree
import Paper7.GridCanonical

namespace Paper7.GridHamiltonian

open PermanentEncoding PortPolynomial CNFCloning
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Nontrivial R] {N k : ℕ}
  (G : Fin N → Fin N → Bool) (root : Fin N)

noncomputable local instance positionDecidable {V : Type} (F : DefinitionalCNF.CNF V) :
    DecidableEq (Position F) := fun _ _ => Classical.propDecidable _

noncomputable def polynomial (node : Fin k → R) (X : Fin N×Fin N → R) :
    MvPolynomial (Position (HamiltonianPorts.formula G root)) R :=
  GridNetwork.polynomial node (owner (HamiltonianPorts.formula G root))
    (CNFPortNetwork.clauseEnd (HamiltonianPorts.formula G root))
    (WireCopies.table (owner (HamiltonianPorts.formula G root)) (HamiltonianPorts.weights G root X))
    (CNFPortNetwork.clauseTable (HamiltonianPorts.formula G root))

theorem coefficient (node : Fin k → R) (h : NativeProbes.Separated node) (hk : 2≤k)
    (X : Fin N×Fin N → R) :
    MvPolynomial.coeff (BoxTop.exponent (k-1))
      (GridInterpolation.remainder node (polynomial G root node X))=
      HamiltonianPolynomial.polynomial G X := by
  rw [polynomial]
  have hc := GridNetwork.contraction node h hk (owner (HamiltonianPorts.formula G root))
    (CNFPortNetwork.clauseEnd (HamiltonianPorts.formula G root))
    (WireCopies.table (owner (HamiltonianPorts.formula G root)) (HamiltonianPorts.weights G root X))
    (CNFPortNetwork.clauseTable (HamiltonianPorts.formula G root))
  exact hc.trans ((CNFPortNetwork.models_sum _ _).trans (HamiltonianPorts.weighted_sum G root X))

theorem degree (node : Fin k → R) (hk : 2≤k) (X : Fin N×Fin N → R)
    (e : Position (HamiltonianPorts.formula G root)) : (polynomial G root node X).degreeOf e≤k :=
  GridNetwork.degree node hk _ _ _ _ e

theorem canonical (node : Fin k → R) (h : NativeProbes.Separated node) (hk : 2≤k)
    (X : Fin N×Fin N → R) :
    ∃! Q : MvPolynomial (Position (HamiltonianPorts.formula G root)) R,
      (∀ e,Q.degreeOf e<k) ∧ ∀ u : Position (HamiltonianPorts.formula G root) → Fin k,
        MvPolynomial.eval (fun e => node (u e)) Q=
        MvPolynomial.eval (fun e => node (u e)) (polynomial G root node X) :=
  GridInterpolation.canonical node h (by omega) _

#print axioms coefficient
#print axioms degree
#print axioms canonical

end Paper7.GridHamiltonian
