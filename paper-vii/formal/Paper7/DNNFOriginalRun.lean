import Paper7.DNNFOriginalSourceFile

/-! Compile from a binary source tape without an input proof or a supplied
width. Materialize each proper gate record once before scanning its children.
The correctness theorems apply to every successfully parsed valid primal
decomposition. -/
namespace Paper7.DNNF.OrdinarySource
open DefinitionalCNF BitStream OrdinaryFile OrdinaryScan OrdinaryTree
variable {V W : Type} [DecidableEq V] [DecidableEq W] {n m g : ℕ}

def widthOf : OrdinaryTree.Tree V → ℕ
  | .single b => b.vars.card
  | .attach p q => max (widthOf p) (widthOf q)

omit [DecidableEq V] in
theorem widthOf_le (t : OrdinaryTree.Tree V) (w : ℕ) : t.bounded w ↔ widthOf t ≤ w := by
  induction t with
  | single b => rfl
  | attach p q hp hq => exact (and_congr hp hq).trans max_le_iff.symm

theorem finish_width (names : V ≃ Fin n) (t : OrdinaryTree.Tree V) (w : ℕ)
    (hw : t.bounded w) : (t.finish names).tree.bounded w :=
  Binary.ordered_bridge_bounded names _ _ w (by simp) (t.build_size names w hw).1

def materialize (D : DAG V g) : DAG V g :=
  let cells : Vector ((i : Fin g) × Gate V (Fin i.val)) g :=
    Vector.ofFn (fun i : Fin g => ⟨i,D.node i⟩)
  let node (i : Fin g) : Gate V (Fin i.val) :=
    cast (by simp [cells]) cells[i.val].2
  ⟨node,D.root⟩

omit [DecidableEq V] in
theorem materialize_eq (D : DAG V g) : materialize D = D := by
  cases D with
  | mk node root =>
    simp [materialize]
    funext i
    apply eq_of_heq
    apply HEq.trans (cast_heq _ _)
    have second {u v : (i : Fin g) × Gate V (Fin i.val)} (h : u = v) : HEq u.2 v.2 := by
      cases h
      rfl
    apply second (v := ⟨i,node i⟩)
    simp

def generate (names : V ≃ Fin n) (s : Shape V) (F : CNF V) : (g : ℕ) × DAG V g :=
  let t := s.asTree.forFormula F
  let w := widthOf t
  let bw := (widthOf_le t w).mpr le_rfl
  let B := (t.finish names).tree
  let T := B.orderedRecords names
  let limits := B.ordered_bounded names w (finish_width names t w bw)
  ⟨_,materialize (T.table limits).dag⟩

theorem geometric_width (s : Shape V) (F : CNF V) :
    widthOf (s.asTree.forFormula F) = widthOf s.asTree := by
  let t := s.asTree
  let U := t.forFormula F
  have eq (w : ℕ) : widthOf U ≤ w ↔ widthOf t ≤ w :=
    (widthOf_le U w).symm.trans ((t.place_bounded _ w).trans (widthOf_le t w))
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem generate_spec (names : V ≃ Fin n) (s : Shape V) (F : CNF V)
    (conn : s.asTree.connected) (cover : s.asTree.primal F) :
    let D := generate names s F
    let w := widthOf s.asTree
    D.1 ≤ s.asTree.size * (w+3) * 2^w * 5 ∧ D.2.Decomp ∧ D.2.Deterministic ∧
      ∀ z, D.2.sem z D.2.root ↔ Holds F z := by
  let w := widthOf (s.asTree.forFormula F)
  have bw := (widthOf_le s.asTree w).mpr (geometric_width s F).symm.le
  have cert := Tree.verifier_spec names s.asTree F w conn bw cover
  have same : generate names s F = Tree.verifier names s.asTree F w conn bw := by
    simp only [generate,Tree.verifier,Tree.full,materialize_eq,w]
  change (generate names s F).1 ≤ _ ∧ _
  rw [same,←geometric_width s F]
  exact cert

def run (names : (V ⊕ W) ≃ Fin n) (externals : V ≃ Fin m) (prune : Bool)
    (tape : Tape) : Option Tape := do
  let ((s,F),tail) ← (sourceCodec ((address n).via names)).parse tape
  if !tail.isEmpty then return ← none
  let D := generate names s F
  let P := if prune then projected D.2 else D.2.project
  return (file ((address m).via externals)).bits ⟨D.1,P⟩

theorem run_projection (names : (V ⊕ W) ≃ Fin n) (externals : V ≃ Fin m)
    (tape : Tape) (s : Shape (V ⊕ W)) (F : CNF (V ⊕ W))
    (input : (sourceCodec ((address n).via names)).parse tape = some ((s,F),[]))
    (conn : s.asTree.connected) (cover : s.asTree.primal F) :
    let w := widthOf s.asTree
    ∃ (g : ℕ) (D : DAG V g) (out : Tape), g ≤ s.asTree.size*(w+3)*2^w*5 ∧
      run names externals false tape = some out ∧
      (file ((address m).via externals)).parse out = some (⟨g,D⟩,[]) ∧
      out.length ≤ bitsBound g (addressWidth m) ∧ D.Decomp ∧
      ∀ x, D.sem x D.root ↔ ∃ y : W → Bool, Holds F (Sum.elim x y) := by
  let D := generate names s F
  let P := D.2.project
  let a := (address m).via externals
  obtain ⟨size,hd,_,eq⟩ := generate_spec names s F conn cover
  obtain ⟨parse,len⟩ := round_trip a (addressWidth m) (fun _ => le_rfl) P
  refine ⟨D.1,P,(file a).bits ⟨D.1,P⟩,size,?_,parse,len,D.2.project_decomp hd,fun x =>
    (D.2.project_sem hd _ x).trans (exists_congr fun y => eq (Sum.elim x y))⟩
  simp [run,input,D,P,a]

theorem run_deterministic (names : (V ⊕ W) ≃ Fin n) (externals : V ≃ Fin m)
    (tape : Tape) (s : Shape (V ⊕ W)) (F : CNF (V ⊕ W))
    (input : (sourceCodec ((address n).via names)).parse tape = some ((s,F),[]))
    (conn : s.asTree.connected) (cover : s.asTree.primal F)
    (unique : ∀ (x : V → Bool) (y z : W → Bool), Holds F (Sum.elim x y) →
      Holds F (Sum.elim x z) → y = z) :
    let w := widthOf s.asTree
    ∃ (g : ℕ) (D : DAG V g) (out : Tape), g ≤ s.asTree.size*(w+3)*2^w*5 ∧
      run names externals true tape = some out ∧
      (file ((address m).via externals)).parse out = some (⟨g,D⟩,[]) ∧
      out.length ≤ bitsBound g (addressWidth m) ∧ D.Decomp ∧ D.Deterministic ∧
      ∀ x, D.sem x D.root ↔ ∃ y : W → Bool, Holds F (Sum.elim x y) := by
  let D := generate names s F
  let P := projected D.2
  let a := (address m).via externals
  obtain ⟨size,hd,det,eq⟩ := generate_spec names s F conn cover
  have uniq : UniqueWitness D.2 := fun x y z hy hz => unique x y z ((eq _).mp hy) ((eq _).mp hz)
  obtain ⟨pdec,pdet,sem⟩ := projected_correct D.2 hd det uniq
  obtain ⟨parse,len⟩ := round_trip a (addressWidth m) (fun _ => le_rfl) P
  refine ⟨D.1,P,(file a).bits ⟨D.1,P⟩,size,?_,parse,len,pdec,pdet,fun x =>
    (sem x).trans (exists_congr fun y => eq (Sum.elim x y))⟩
  simp [run,input,D,P,a]

end Paper7.DNNF.OrdinarySource

#print axioms Paper7.DNNF.OrdinarySource.generate_spec
#print axioms Paper7.DNNF.OrdinarySource.run_projection
#print axioms Paper7.DNNF.OrdinarySource.run_deterministic
