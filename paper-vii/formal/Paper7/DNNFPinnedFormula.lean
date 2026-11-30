import Paper7.DNNFCentral
import PinnedCNF

/-! The separated external predicate is the true zero/one model count of the
ordinary pinned graph CNF. Stored edges may include the two orientations of
an undirected edge; both occurrences are counted in the input size. -/

namespace Paper7.DNNF

variable {V : Type} [Fintype V] [DecidableEq V]

theorem Graph.pinned_edges (G : Graph V) (x : V → Bool) :
    PinnedCNF.AllEdges G.edges x ↔ G.pos x := by
  constructor
  · intro h a b he; exact h (a,b) ((G.mem_edges a b).2 he)
  · rintro h ⟨a,b⟩ he; exact h a b ((G.mem_edges a b).1 he)

open scoped Classical in
theorem Graph.pinned_count (G : Graph V) (x : V→Bool) :
    PinnedCNF.modelCount (PinnedCNF.formula G.edges x) = if G.pos x then 1 else 0 := by
  rw [PinnedCNF.count_eq_indicator]
  simp only [G.pinned_edges x]

theorem Graph.pinned_sat (G : Graph V) (x : V→Bool) :
    (∃ y, Std.Sat.CNF.Sat y (PinnedCNF.formula G.edges x)) ↔ G.pos x :=
  (PinnedCNF.satisfiable_iff _ _).trans (G.pinned_edges x)

theorem Graph.pinned_clause_count (G : Graph V) (Δ : ℕ) (hd : ∀ v, (G.adj v).card≤Δ) (x : V→Bool) :
    (PinnedCNF.formula G.edges x).length ≤ Fintype.card V+Fintype.card V*Δ := by
  simpa [PinnedCNF.formula] using Nat.add_le_add_left (G.edges_card Δ hd) (Fintype.card V)

end Paper7.DNNF

#print axioms Paper7.DNNF.Graph.pinned_count
#print axioms Paper7.DNNF.Graph.pinned_sat
#print axioms Paper7.DNNF.Graph.pinned_clause_count
