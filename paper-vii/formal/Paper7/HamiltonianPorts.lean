import Paper7.CNFPortNetwork
import Paper7.LinearHamiltonian
import Paper7.WeightedInjection
import Paper7.CNFCloningMarked

/-! The degree-two construction uses a real graph verifier, not an
assumed tensor whose contraction has the desired polynomial. -/

namespace Paper7.HamiltonianPorts

open PermanentEncoding HamiltonianWitness DefinitionalCNF
open scoped BigOperators Classical

noncomputable local instance positionDecidable {V : Type} (F : CNF V) :
    DecidableEq (CNFCloning.Position F) := fun _ _ => Classical.propDecidable _

variable {N : ℕ} (G : Fin N → Fin N → Bool) (root : Fin N)

abbrev Variables := LinearHamiltonian.Variables (src G) (dst G)
  (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G) (Nat.clog 2 N)

noncomputable def formula : CNF (Variables G root) :=
  LinearHamiltonian.formula (src G) (dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
    root (GraphEdgeLists.all G) (Nat.clog 2 N)

noncomputable def mark (e : Edge G) : Variables G root :=
  LinearHamiltonian.edgeRoot (src G) (dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
    root (GraphEdgeLists.all G) (Nat.clog 2 N) e

theorem mark_injective : Function.Injective (mark G root) := by
  intro e f h
  exact Sum.inl.inj (Sum.inl.inj ((CNFCloning.root_unique _ _ _).mp h))

variable {R : Type} [CommRing R]

noncomputable def weights (X : Fin N×Fin N → R) : Variables G root → Bool → R :=
  WeightedInjection.weights (mark G root) (fun e => X e.val)

theorem weighted_sum (X : Fin N×Fin N → R) :
    (∑ y : {y : Variables G root → Bool // Holds (formula G root) y},
      ∏ v,weights G root X v (y.val v))=HamiltonianPolynomial.polynomial G X := by
  simp_rw [weights,WeightedInjection.product _ (mark_injective G root)]
  have hh := LinearHamiltonian.weighted_cycles (src G) (dst G) (GraphEdgeLists.out G)
    (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G) (GraphEdgeLists.mem_all G)
      (GraphEdgeLists.mem_out G) (GraphEdgeLists.mem_incoming G)
      (Nat.le_pow_clog (by decide) N) (fun e b => if b then X e.val else 1)
  have he := HamiltonianPolynomial.cycle_sum G X
  exact hh.trans he

noncomputable def markerPolynomial (X : Fin N×Fin N → R) :
    MvPolynomial (CNFCloning.Position (formula G root)) R :=
  CNFPortNetwork.polynomial (formula G root) (weights G root X)

theorem marker_degree (X : Fin N×Fin N → R) (e : CNFCloning.Position (formula G root)) :
    (markerPolynomial G root X).degreeOf e≤2 := CNFPortNetwork.degree_two _ _ e

theorem coefficient (X : Fin N×Fin N → R) :
    MvPolynomial.coeff (BoxTop.exponent 1)
      (BooleanMultilinear.linearize (markerPolynomial G root X))=
      HamiltonianPolynomial.polynomial G X := by
  have hh := CNFPortNetwork.coefficient (formula G root) (weights G root X)
  exact hh.trans (weighted_sum G root X)

theorem formula_size : Fintype.card (Variables G root)≤1000*(N+1)^2*(Nat.clog 2 N+1) ∧
    (formula G root).length≤1000*(N+1)^2*(Nat.clog 2 N+1) :=
  LinearHamiltonian.graph_size G root

theorem local_arity : (∀ c∈formula G root,c.length≤3) ∧
    (∀ v,CNFCloning.occurrences (formula G root) v≤3) := by
  exact ⟨CNFCloning.encode_width _ (TruthCNF.output_size _ _).2,CNFCloning.occurrence_three _⟩

#print axioms mark_injective
#print axioms weighted_sum
#print axioms marker_degree
#print axioms coefficient
#print axioms formula_size
#print axioms local_arity

end Paper7.HamiltonianPorts
