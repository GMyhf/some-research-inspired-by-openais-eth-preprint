import Paper7.DNNFOriginalRawTruth

/-! Compose every physical stage, from raw original bag-name and CNF
input pins down to the serialized root and gate bits. The total charge
adds generated binary gates and the streaming output's reads and writes. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation BitRows OrdinarySource DefinitionalCNF
variable {I V W : Type} [DecidableEq V] [DecidableEq W] {m n a w : ℕ}

def runPlan (m n : ℕ) (prune : Bool) (P : RecordPlan I (addressWidth (m+n)) w) (v : I→Bool) :=
  let data := P.compile.run v
  let out := compileBits (m := m) (n := n) prune data
  (out.1,P.compile.gates + (compiler m n P.layout.count w prune).gates + out.2)

theorem compile_cast {N M : ℕ} (h : N=M) (prune : Bool)
    (x : NicePin (addressWidth (m+n)) N w→Bool) (y : NicePin (addressWidth (m+n)) M w→Bool)
    (same : ∀ p,x p=y (cast (congrArg (fun j=>NicePin (addressWidth (m+n)) j w) h) p)) :
    compileBits (m := m) (n := n) prune x = compileBits (m := m) (n := n) prune y := by
  subst M
  exact congrArg (compileBits (m := m) (n := n) prune) (funext same)

def suffixPrice (m n N w : ℕ) (prune : Bool) :=
  let g := N*2^w*5
  nicePrice (addressWidth (m+n)) N w +
    ((if prune then markPrice g else 1)+g*rowPrice m n g+3*g+3*bitsBound g (addressWidth m))

theorem Represents.output {P : RecordPlan I (addressWidth (m+n)) w} (e : V≃Fin m) (f : W≃Fin n) (v : I→Bool)
    (t : Binary (V ⊕ W)) (rep : Represents (joined e f) v P t) (hw : t.bounded w) (prune : Bool) :
    let T := Binary.orderedRecords (joined e f) t
    let h := t.ordered_bounded (joined e f) w hw
    let D := (T.table h).dag
    (runPlan m n prune P v).1 = (file ((address m).via e)).bits ⟨t.size*2^w*5,selected prune D⟩ ∧
    (runPlan m n prune P v).2 ≤ P.compile.gates+suffixPrice m n t.size w prune := by
  let h := t.ordered_bounded (joined e f) w hw
  have count := (congrArg Layout.count rep.layout).trans (skeleton_count t)
  have same := compile_cast count prune (P.compile.run v) _ (rep.compile h)
  have cost := compileBits_cost e f _ h prune
  dsimp only
  constructor
  · change (compileBits (m := m) (n := n) prune (P.compile.run v)).1=_
    rw [same]
    exact compileBits_exact e f _ h prune
  · change P.compile.gates + (compiler m n P.layout.count w prune).gates + (compileBits (m := m) (n := n) prune (P.compile.run v)).2 ≤ _
    rw [same,Nat.add_assoc]
    apply Nat.add_le_add_left
    rw [count]
    exact cost

def rawPrice (a w S h c K N : ℕ) :=
  let C := coordPrice a w S
  N*planPrice a w C (C+2^w*tablePrice a w S h c K)+2

def rawRun (m n w : ℕ) (prune : Bool) (s : Shape (BitRows.Name I (addressWidth (m+n))))
    (f : List (List (Signed I (addressWidth (m+n))))) (v : I→Bool) :=
  runPlan m n prune (originalPlan s (rawSite w s f)) v

theorem padded_root_spec (e : V≃Fin m) (B : Binary V) (w : ℕ)
    (empty : B.bag=∅) (ok : B.valid) (hw : B.bounded w) :
    let T := B.orderedRecords e
    let bound := B.ordered_bounded e w hw
    let D := (T.table bound).dag
    D.Decomp ∧ D.Deterministic ∧ ∀ z,D.sem z D.root ↔ B.holds z := by
  let T := B.orderedRecords e
  let bound := B.ordered_bounded e w hw
  have v := B.ordered_valid e ok
  have zero : T.bag T.root = ∅ := by
    change (B.nodeAt (B.number B.top)).bag = ∅
    rw [Binary.nodeAt_root]
    exact empty
  refine ⟨T.table_decomp bound v,T.table_deterministic bound,fun z=>?_⟩
  apply (T.compile_root bound v zero z).trans
  change (Binary.orderedRecords e B).actual z (B.number B.top) ↔ B.holds z
  rw [Binary.ordered_actual,Binary.nodeAt_root]

theorem raw_output (e : V≃Fin m) (f : W≃Fin n) (v : I→Bool) (w : ℕ) (prune : Bool)
    (s : Shape (BitRows.Name I (addressWidth (m+n)))) (F : List (List (Signed I (addressWidth (m+n)))))
    (fit : ∀p∈occurrences s,(keyValue v p).toNat<m+n)
    (conn : (actualTree v s).connected) (cover : (actualTree v s).primal (F.map (List.map (actual v))))
    (hw : (actualTree v s).bounded w) :
    let N := leaves s*(w+3)-1
    let g := N*2^w*5
    let out := rawRun m n w prune s F v
    ∃ D : DAG (V ⊕ W) g,
      (file ((address m).via e)).parse out.1=some (⟨g,selected prune D⟩,[]) ∧
      out.1.length ≤ bitsBound g (addressWidth m) ∧
      out.2 ≤ rawPrice (addressWidth (m+n)) w (occurrences s).length (height s) F.length (literals F) N
        +suffixPrice m n N w prune ∧ D.Decomp ∧ D.Deterministic ∧
      ∀ z,D.sem z D.root ↔ Holds (F.map (List.map (actual v))) (liftValues (joined e f) z) := by
  let names := joined e f
  let A := rawLabel names v w s F
  let tree := treeOf s A
  let B := closedTree names w tree
  have rep := raw_realize names v w s F fit hw
  obtain ⟨empty,valid,bw,sz,truth⟩ := closed_spec names w tree (raw_connected names v w s F fit conn) (raw_width names v w s F fit hw)
  change B.size+1=tree.size*(w+3) at sz
  have ct : tree.size=leaves s := treeOf_size _ _
  rw [ct] at sz
  have N : leaves s*(w+3)-1=B.size := by omega
  dsimp only
  rw [N]
  let D := ((B.orderedRecords names).table (B.ordered_bounded names w bw)).dag
  refine ⟨D,?_⟩
  obtain ⟨pack,work⟩ := rep.output e f v B bw prune
  change (rawRun m n w prune s F v).1 = (file ((address m).via e)).bits ⟨_,selected prune D⟩ at pack
  rw [pack]
  obtain ⟨parser,bytes⟩ := round_trip ((address m).via e) (addressWidth m) (fun _=>le_rfl) (selected prune D)
  have price := raw_cost w s F
  have count := (congrArg Layout.count rep.layout).trans (skeleton_count B)
  have costEq := congrArg (rawPrice (addressWidth (m+n)) w (occurrences s).length (height s) F.length (literals F)) count
  have bound := price.trans costEq.le
  obtain ⟨dec,det,root⟩ := padded_root_spec names B w empty valid bw
  exact ⟨parser,bytes,work.trans (Nat.add_le_add_right bound _),dec,det,fun z =>
    (root z).trans ((truth z).trans (raw_truth names v w s F fit conn cover hw z))⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.Represents.output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.raw_output
