import Paper7.DNNFOriginalGenerate

/-! A single ordered compiler accepts an indexed primal decomposition and
its signed source formula and emits a parseable projected gate sequence.
No decomposition normalization, mask, or output DAG is an input. -/
namespace Paper7.DNNF.OrdinaryTree.Tree
open DefinitionalCNF OrdinaryFile OrdinaryScan BitStream
variable {V W : Type} [DecidableEq V] [DecidableEq W] {a m : ℕ}

def verifier (names : V ≃ Fin a) (t : Tree V) (F : CNF V) (w : ℕ)
    (conn : t.connected) (width : t.bounded w) : (g : ℕ) × DAG V g :=
  let t' := t.forFormula F
  let D := full names t' w (t.place_connected _ conn) ((t.place_bounded _ w).mpr width)
  ⟨_,D⟩

theorem verifier_spec (names : V ≃ Fin a) (t : Tree V) (F : CNF V) (w : ℕ)
    (conn : t.connected) (width : t.bounded w) (cover : t.primal F) :
    let D := verifier names t F w conn width
    D.1 ≤ t.size*(w+3)*2^w*5 ∧ D.2.Decomp ∧ D.2.Deterministic ∧
      ∀ z, D.2.sem z D.2.root ↔ Holds F z := by
  let t' := t.forFormula F
  have vc := t.place_connected (F.map clauseConstraint) conn
  have vw := (t.place_bounded (F.map clauseConstraint) w).mpr width
  obtain ⟨hd,det,eq⟩ := full_spec names t' w vc vw
  have sz := (finish_spec names t' w vc vw).2.2.2.1
  have st : t'.size = t.size := (t.place_shape _).2.2
  rw [st] at sz
  exact ⟨Nat.mul_le_mul_right 5 (Nat.mul_le_mul_right _ sz),hd,det,
    fun z => (eq z).trans (t.forFormula_correct F conn cover z)⟩

def emit (coordinates : V ⊕ W ≃ Fin a) (externals : V ≃ Fin m)
    (t : Tree (V ⊕ W)) (F : CNF (V ⊕ W)) (w : ℕ) (conn : t.connected)
    (width : t.bounded w) (prune : Bool) : Tape :=
  let D := verifier coordinates t F w conn width
  let P := if prune then projected D.2 else D.2.project
  (file ((address m).via externals)).bits ⟨D.1,P⟩

theorem emit_projection (coordinates : V ⊕ W ≃ Fin a) (externals : V ≃ Fin m)
    (t : Tree (V ⊕ W)) (F : CNF (V ⊕ W)) (w : ℕ) (conn : t.connected)
    (width : t.bounded w) (cover : t.primal F) :
    let tape := emit coordinates externals t F w conn width false
    ∃ (g : ℕ) (P : DAG V g), g ≤ t.size*(w+3)*2^w*5 ∧
      (file ((address m).via externals)).parse tape = some (⟨g,P⟩,[]) ∧
      tape.length ≤ bitsBound g (addressWidth m) ∧ P.Decomp ∧
      ∀ x, P.sem x P.root ↔ ∃ y : W → Bool, Holds F (Sum.elim x y) := by
  let D := verifier coordinates t F w conn width
  obtain ⟨sz,hd,_,eq⟩ := verifier_spec coordinates t F w conn width cover
  have rep := round_trip ((address m).via externals) (addressWidth m) (fun _ => le_rfl) D.2.project
  exact ⟨D.1,D.2.project,sz,rep.1,rep.2,D.2.project_decomp hd,fun x =>
    (D.2.project_sem hd D.2.root x).trans (exists_congr fun y => eq (Sum.elim x y))⟩

theorem emit_unique (coordinates : V ⊕ W ≃ Fin a) (externals : V ≃ Fin m)
    (t : Tree (V ⊕ W)) (F : CNF (V ⊕ W)) (w : ℕ) (conn : t.connected)
    (width : t.bounded w) (cover : t.primal F)
    (unique : ∀ (x : V → Bool) (y z : W → Bool), Holds F (Sum.elim x y) →
      Holds F (Sum.elim x z) → y = z) :
    let tape := emit coordinates externals t F w conn width true
    ∃ (g : ℕ) (P : DAG V g), g ≤ t.size*(w+3)*2^w*5 ∧
      (file ((address m).via externals)).parse tape = some (⟨g,P⟩,[]) ∧
      tape.length ≤ bitsBound g (addressWidth m) ∧ P.Decomp ∧ P.Deterministic ∧
      ∀ x, P.sem x P.root ↔ ∃ y : W → Bool, Holds F (Sum.elim x y) := by
  let D := verifier coordinates t F w conn width
  obtain ⟨sz,hd,det,eq⟩ := verifier_spec coordinates t F w conn width cover
  have uniq : UniqueWitness D.2 := fun x y z hy hz => unique x y z ((eq _).mp hy) ((eq _).mp hz)
  obtain ⟨pd,pdet,h⟩ := projected_correct D.2 hd det uniq
  have out := round_trip ((address m).via externals) (addressWidth m) (fun _ => le_rfl) (projected D.2)
  exact ⟨D.1,projected D.2,sz,out.1,out.2,pd,pdet,fun x =>
    (h x).trans (exists_congr fun y => eq (Sum.elim x y))⟩

end Paper7.DNNF.OrdinaryTree.Tree

#print axioms Paper7.DNNF.OrdinaryTree.Tree.verifier_spec
#print axioms Paper7.DNNF.OrdinaryTree.Tree.emit_projection
#print axioms Paper7.DNNF.OrdinaryTree.Tree.emit_unique
