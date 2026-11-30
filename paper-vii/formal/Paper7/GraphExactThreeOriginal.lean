import Paper7.GraphExactThreeOccurrence
import Paper7.HamiltonianPolynomial

/-! Parsimony, unchanged public literal roots, exact width and bounded
occurrences for both original weighted graph encodings. -/
namespace Paper7.GraphExactThree
open DefinitionalCNF CNFCloning HamiltonianPolynomial
open scoped BigOperators Classical
variable {V : Type} [Fintype V] [DecidableEq V] (F : CNF V)

abbrev Variables := Name (clean F)
def formula := expanded (clean F)

def correspondence : {y : Variables F→Bool // Holds (formula F) y} ≃ {x : V→Bool // Holds F x} :=
  (models (clean F)).trans (Equiv.subtypeEquivRight (fun x => clean_value F x))

theorem weighted {R : Type*} [AddCommMonoid R] (w : (V→Bool)→R) :
    (∑ y : {y : Variables F→Bool // Holds (formula F) y},w (y.val∘Sum.inl))=
      ∑x : {x : V→Bool // Holds F x},w x.val :=
  Equiv.sum_comp (correspondence F) (fun x => w x.val)

theorem resources (W : ∀c∈F,c.length≤3) (C : ℕ) (bound : ∀v,occurrences F v≤C) :
    Fintype.card (Variables F)≤Fintype.card V+3*F.length ∧ (formula F).length≤8*F.length ∧
      (∀c∈formula F,c.length=3 ∧ (c.map Prod.fst).Nodup) ∧ ∀v,occurrences (formula F) v≤max C 8 := by
  obtain ⟨size,rows⟩:=clean_data F W
  obtain ⟨blocks,three⟩:=expanded_shape (clean F) rows
  refine ⟨(names_count _).trans (by omega),blocks.trans (Nat.mul_le_mul_left _ size),three,?_⟩
  intro v
  cases v with
  | inl v =>
    rw [formula,old_occurs]
    exact ((clean_occurs F v).trans (bound v)).trans (le_max_left ..)
  | inr s => exact (private_occurs _ rows s.1 s.2).trans (le_max_right ..)

variable {N : ℕ} {R : Type*} [CommSemiring R]

theorem hamiltonian (G : Fin N→Fin N→Bool) (r : Fin N) (X : Fin N×Fin N→R) :
    (∑y : {y : Variables (graphFormula G r)→Bool // Holds (formula (graphFormula G r)) y},
      ∏e,if y.val (.inl (graphEdgeRoot G r e)) then X e.val else 1)=polynomial G X := by
  exact (weighted (graphFormula G r) (fun x => ∏e,if x (graphEdgeRoot G r e) then X e.val else 1)).trans (exact_polynomial G r X)

theorem permanent (G : Fin N→Fin N→Bool) (X : Fin N×Fin N→R) :
    let f:=MatchingCNF.formula (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
    let E:=CNFCloning.encode f
    (∑y : {y : Variables E→Bool // Holds (formula E) y},∏e,if y.val (.inl (CNFCloning.root f e)) then X e.val else 1)=
      (PermanentEncoding.matrix G X).permanent := by
  let base_:=MatchingCNF.formula (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
  apply (weighted (CNFCloning.encode base_) (fun x => ∏ e : PermanentEncoding.Edge G,if x (CNFCloning.root base_ e) then X e.val else 1)).trans
  exact PermanentEncoding.cnf_permanent G _ _ (GraphEdgeLists.mem_out G) (GraphEdgeLists.mem_incoming G) X

end Paper7.GraphExactThree
#print axioms Paper7.GraphExactThree.resources
#print axioms Paper7.GraphExactThree.hamiltonian
#print axioms Paper7.GraphExactThree.permanent
