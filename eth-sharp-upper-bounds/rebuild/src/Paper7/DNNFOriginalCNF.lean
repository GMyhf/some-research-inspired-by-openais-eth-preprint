import Paper7.DNNFOriginalCompiler
import Paper7.DNNFOriginalPlacement
import Paper7.DefinitionalCNF

/-! Compile the original list of signed clauses from its ordinary primal
decomposition, including empty clauses, repeated literals, and unused variables.
The projection premise concerns full satisfying witnesses of the original CNF. -/
noncomputable section
namespace Paper7.DNNF.OrdinaryTree
open DefinitionalCNF
open scoped Classical
variable {V W : Type} [DecidableEq V] [DecidableEq W]

def clauseVars (c : Clause V) : Finset V := (c.map Prod.fst).toFinset

def clauseConstraint (c : Clause V) : Constraint V where
  vars := clauseVars c
  test a := clauseValue (Tree.rowExtension (clauseVars c) a) c

theorem clause_read (c : Clause V) (z : V → Bool) :
    (clauseConstraint c).read z = clauseValue z c := by
  let ez := Tree.rowExtension (clauseVars c) (fun i => z i.val)
  have agrees (l : Literal V) (hl : l ∈ c) : literalValue ez l = literalValue z l := by
    have h : l.1 ∈ clauseVars c := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    simp only [literalValue, ez, Tree.rowExtension, dif_pos h]
  change c.any (literalValue ez) = c.any (literalValue z)
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨l,hl,h⟩ => ⟨l,hl,(agrees l hl) ▸ h⟩,
    fun ⟨l,hl,h⟩ => ⟨l,hl,(agrees l hl).symm ▸ h⟩⟩

namespace Tree

/-- Standard undirected primal co-occurrence condition. It only requests a
bag for each pair of distinct variables in a clause and single-variable
coverage of occurring coordinates. It supplies no whole-clause locations. -/
def primal (t : Tree V) (F : CNF V) : Prop :=
  ∀ c ∈ F, t.covers (clauseVars c)

def forFormula (t : Tree V) (F : CNF V) : Tree V := t.place (F.map clauseConstraint)

theorem forFormula_correct (t : Tree V) (F : CNF V) (conn : t.connected)
    (primalCover : t.primal F) (z : V → Bool) :
    (t.forFormula F).holds z ↔ Holds F z := by
  have cover (d : Constraint V) (hd : d ∈ F.map clauseConstraint) : t.covers d.vars := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    exact primalCover c hc
  rw [forFormula, place_correct _ _ _ conn cover]
  constructor
  · intro h c hc
    exact (clause_read c z) ▸ h _ (List.mem_map_of_mem hc)
  · intro h d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    rw [clause_read]
    exact h c hc

theorem cnf_relation (t : Tree V) (F : CNF V) (w : ℕ) (conn : t.connected)
    (width : t.bounded w) (primalCover : t.primal F) :
    ∃ (g : ℕ) (C : DAG V g), g ≤ t.size * (w+3) * 2^w * 5 ∧ C.Decomp ∧
      C.Deterministic ∧ ∀ z, C.sem z C.root ↔ Holds F z := by
  obtain ⟨g,C,hg,hd,det,h⟩ := (t.forFormula F).compile_relation w
    (t.place_connected _ conn) ((t.place_bounded _ w).mpr width)
  rw [forFormula,(place_shape t _).2.2] at hg
  exact ⟨g,C,hg,hd,det,fun z => (h z).trans (forFormula_correct t F conn primalCover z)⟩

theorem cnf_projection (t : Tree (V ⊕ W)) (F : CNF (V ⊕ W)) (w : ℕ) (conn : t.connected)
    (width : t.bounded w) (primalCover : t.primal F) :
    ∃ (g : ℕ) (C : DAG V g), g ≤ t.size * (w+3) * 2^w * 5 ∧ C.Decomp ∧
      ∀ x, C.sem x C.root ↔ ∃ y : W → Bool, Holds F (Sum.elim x y) := by
  obtain ⟨g,C,hg,hd,h⟩ := (t.forFormula F).compile_projection w
    (t.place_connected _ conn) ((t.place_bounded _ w).mpr width)
  rw [forFormula,(place_shape t _).2.2] at hg
  exact ⟨g,C,hg,hd,fun x => (h x).trans (exists_congr fun y =>
    forFormula_correct t F conn primalCover (Sum.elim x y))⟩

theorem cnf_unique_projection (t : Tree (V ⊕ W)) (F : CNF (V ⊕ W)) (w : ℕ)
    (conn : t.connected) (width : t.bounded w) (primalCover : t.primal F)
    (unique : ∀ (x : V → Bool) (y z : W → Bool), Holds F (Sum.elim x y) →
      Holds F (Sum.elim x z) → y = z) :
    ∃ (g : ℕ) (C : DAG V g), g ≤ t.size * (w+3) * 2^w * 5 ∧ C.Decomp ∧
      C.Deterministic ∧ ∀ x, C.sem x C.root ↔ ∃ y : W → Bool, Holds F (Sum.elim x y) := by
  have uniqueTree (x : V → Bool) (y z : W → Bool)
      (hy : (t.forFormula F).holds (Sum.elim x y))
      (hz : (t.forFormula F).holds (Sum.elim x z)) : y = z :=
    unique x y z ((forFormula_correct t F conn primalCover _).mp hy)
      ((forFormula_correct t F conn primalCover _).mp hz)
  obtain ⟨g,C,hg,hd,det,h⟩ := (t.forFormula F).compile_unique_projection w
    (t.place_connected _ conn) ((t.place_bounded _ w).mpr width) uniqueTree
  rw [forFormula,(place_shape t _).2.2] at hg
  exact ⟨g,C,hg,hd,det,fun x => (h x).trans (exists_congr fun y =>
    forFormula_correct t F conn primalCover (Sum.elim x y))⟩

end Tree
end Paper7.DNNF.OrdinaryTree

#print axioms Paper7.DNNF.OrdinaryTree.clause_read
#print axioms Paper7.DNNF.OrdinaryTree.Tree.forFormula_correct
#print axioms Paper7.DNNF.OrdinaryTree.Tree.cnf_relation
#print axioms Paper7.DNNF.OrdinaryTree.Tree.cnf_projection
#print axioms Paper7.DNNF.OrdinaryTree.Tree.cnf_unique_projection
