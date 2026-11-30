import SharpSparseAccumulator
import Paper7.NativeDfsFiniteDispatch

namespace ETHSharpOuter.SparseDfs
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

def stateFile (static remain total : Word) : Word := pair static (pair remain total)

structure LeafEvent where
  request : Word
  static : Word
  remain : Word
  add : Addition

def LeafEvent.input (l : LeafEvent) : Word :=
  pair l.request (stateFile l.static l.remain (mask l.add.width l.add.old))

def LeafEvent.reply (l : LeafEvent) : Word :=
  pair (mask l.add.width l.add.leaf) l.input

def LeafEvent.output (l : LeafEvent) : Word :=
  decide (l.remain.length=0)::stateFile l.static l.remain (mask l.add.width ((l.add.old+l.add.leaf)%2^l.add.width))

theorem leaf_commit : Prints LeafEvent.reply LeafEvent.output := by
  have got : Prints LeafEvent.reply (fun l : LeafEvent=>mask l.add.width l.add.leaf) := fst_ _ _
  have save : Prints LeafEvent.reply LeafEvent.input := snd_ _ _
  have save' : Prints LeafEvent.reply
      (fun l : LeafEvent=>pair l.request (pair l.static (pair l.remain (mask l.add.width l.add.old)))) := save
  have static := save'.second.first
  have todo := save'.second.second.first
  have acc := save'.second.second.second
  have sum_ := (acc.both got).then_ (modular_add.reindex LeafEvent.add)
  have flag : Prints LeafEvent.reply (fun l : LeafEvent=>[decide (l.remain.length=0)]) := by
    apply (todo.ifEmpty (constant _ [true]) (constant _ [false])).congr
    intro l
    by_cases q:l.remain.length=0 <;> simp [q]
  exact flag.append (static.both (todo.both sum_))

/-- A genuine leaf call and an ordinary modular accumulation occur on
one fixed run. Only the caller's leaf evaluator is supplied externally. -/
theorem leaf_run (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ l : LeafEvent, ∀ t W,
    FileCall.Returns D d (Fields.word l.request) (Fields.word (mask l.add.width l.add.leaf)) t W →
    let P := C*(l.input.length+(mask l.add.width l.add.leaf).length+1)^e
    ∃ u≤P+t,FileCall.Returns Z o (Fields.word l.input) (Fields.word l.output) u (P+W) :=
  callback (fst_ LeafEvent.request (fun l=>stateFile l.static l.remain (mask l.add.width l.add.old)))
    leaf_commit D d

structure BranchEvent where
  left : Word
  right : Word
  static : Word
  remain : Word
  total : Word

def BranchEvent.input (b : BranchEvent) : Word := pair b.left (pair b.right (stateFile b.static b.remain b.total))
def BranchEvent.output (b : BranchEvent) : Word :=
  false :: stateFile b.static (pair b.left (pair b.right b.remain)) b.total

/-- Push exactly two children in DFS order; the physical event contains
neither a leaf list nor a sibling subtree. -/
theorem branch_run : Prints BranchEvent.input BranchEvent.output := by
  have p : Prints BranchEvent.input
      (fun b : BranchEvent => pair b.left (pair b.right (pair b.static (pair b.remain b.total)))) := copy _
  exact (p.second.second.first.both
    ((p.first.both (p.second.first.both p.second.second.second.first)).both p.second.second.second.second)).tag false

#print axioms leaf_run
#print axioms branch_run
end ETHSharpOuter.SparseDfs
