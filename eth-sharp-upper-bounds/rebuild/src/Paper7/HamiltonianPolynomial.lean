import Paper7.HamiltonianCNF
import Paper7.GraphEdgeLists
import Mathlib.Data.Nat.Log

/-! The complete source G3 construction from an actual adjacency matrix:
the polynomial is the usual sum over supported spanning permutations. -/

namespace Paper7.HamiltonianPolynomial

open PermanentEncoding HamiltonianWitness HamiltonianCNF MatchingPermutation
open scoped BigOperators

variable {N : ℕ}

abbrev Supported (G : Fin N → Fin N → Bool) :=
  {f : {f : Equiv.Perm (Fin N) // ∀ v, G v (f v)=true} // f.val.IsCycleOn Set.univ}

noncomputable instance supportedFintype (G : Fin N → Fin N → Bool) : Fintype (Supported G) :=
  Fintype.ofFinite _

noncomputable def supportedEquiv (G : Fin N → Fin N → Bool) :
    CycleSet (src G) (dst G) ≃ Supported G :=
  (matchingEquiv G).subtypeEquiv (fun _ => Iff.rfl)

variable {R : Type*} [CommSemiring R]

noncomputable def polynomial (G : Fin N → Fin N → Bool) (X : Fin N×Fin N → R) : R :=
  ∑ f : Supported G, ∏ v, X (v,f.val.val v)

theorem cycle_sum (G : Fin N → Fin N → Bool) (X : Fin N×Fin N → R) :
    (∑ z : CycleSet (src G) (dst G), ∏ e, if z.val.val e then X e.val else 1)=polynomial G X := by
  classical
  apply Fintype.sum_equiv (supportedEquiv G)
  intro z
  rw [selection_weight (src G) (dst G) z.val.val z.val.property (fun e => X e.val)]
  apply Finset.prod_congr rfl
  intro v _
  have hs := chosen_spec (src G) (dst G) z.val.val z.val.property v
  change X ((src G (chosen (src G) (dst G) z.val.val z.val.property v)),
    dst G (chosen (src G) (dst G) z.val.val z.val.property v)) =
      X (v,dst G (chosen (src G) (dst G) z.val.val z.val.property v))
  rw [hs.1]

abbrev GraphVariables (G : Fin N → Fin N → Bool) (root : Fin N) :=
  Clones (src G) (dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
    root (GraphEdgeLists.all G) (Nat.clog 2 N)

noncomputable def graphFormula (G : Fin N → Fin N → Bool) (root : Fin N) :
    DefinitionalCNF.CNF (GraphVariables G root) :=
  formula (src G) (dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
    root (GraphEdgeLists.all G) (Nat.clog 2 N)

noncomputable def graphEdgeRoot (G : Fin N → Fin N → Bool) (root : Fin N) (e : Edge G) :
    GraphVariables G root :=
  edgeRoot (src G) (dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
    root (GraphEdgeLists.all G) (Nat.clog 2 N) e

theorem exact_polynomial (G : Fin N → Fin N → Bool) (root : Fin N)
    (X : Fin N×Fin N → R) :
    (∑ y : {y : GraphVariables G root → Bool // DefinitionalCNF.Holds (graphFormula G root) y},
      ∏ e, if y.val (graphEdgeRoot G root e) then X e.val else 1)=polynomial G X := by
  exact (weighted_cycles (src G) (dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
    root (GraphEdgeLists.all G) (GraphEdgeLists.mem_all G) (GraphEdgeLists.mem_out G)
    (GraphEdgeLists.mem_incoming G) (Nat.le_pow_clog (by decide) N) (fun e => X e.val)).trans
    (cycle_sum G X)

theorem sparse_graph (G : Fin N → Fin N → Bool) (root : Fin N)
    (hout : ∀ v, (GraphEdgeLists.out G v).length≤3)
    (hin : ∀ v, (GraphEdgeLists.incoming G v).length≤3) :
    Fintype.card (GraphVariables G root)≤6504*N*(Nat.clog 2 N+1)+3 ∧
      (graphFormula G root).length≤8504*N*(Nat.clog 2 N+1)+4 ∧
      (∀ c∈graphFormula G root, c.length≤3) ∧
      (∀ v, CNFCloning.occurrences (graphFormula G root) v≤3) := by
  have hs := sparse_sizes (k:=Nat.clog 2 N) (src G) (dst G) (GraphEdgeLists.out G)
    (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G) (GraphEdgeLists.all_length G hout)
    (support_card (src G) (GraphEdgeLists.out G) (GraphEdgeLists.mem_out G) hout) hout hin
  exact ⟨hs.1,hs.2,degree_three _ _ _ _ _ _⟩

/-- The permanent companion uses the same fully specified adjacency lists,
has linear size and preserves its literal polynomial in all characteristics. -/
theorem sparse_permanent (G : Fin N → Fin N → Bool)
    (hout : ∀ v, (GraphEdgeLists.out G v).length≤3)
    (hin : ∀ v, (GraphEdgeLists.incoming G v).length≤3) :
    Fintype.card (CNFCloning.Clone (MatchingCNF.formula (GraphEdgeLists.out G)
      (GraphEdgeLists.incoming G)))≤63*N ∧
    (CNFCloning.encode (MatchingCNF.formula (GraphEdgeLists.out G)
      (GraphEdgeLists.incoming G))).length≤83*N := by
  have h := MatchingCNF.sparse_bounds (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) hout hin
    (support_card (src G) (GraphEdgeLists.out G) (GraphEdgeLists.mem_out G) hout)
  exact ⟨h.2.1,h.2.2.1⟩

#print axioms supportedEquiv
#print axioms cycle_sum
#print axioms exact_polynomial
#print axioms sparse_graph
#print axioms sparse_permanent

end Paper7.HamiltonianPolynomial
