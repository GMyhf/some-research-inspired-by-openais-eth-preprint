import Paper7.NormalBarrierTracePhysicalPredicate
import Paper7.WordClassPhysicalLists

/-! A private-assignment factor callback reads the original Boolean
circuit, the supplied port bits, the actual private mask and two full
value words. It evaluates that circuit and returns the selected word.
No weighted entry or complete private sum is supplied as an oracle. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedEntryFile
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical QuotientRecovery CircuitLanguages CircuitLanguages.Preparation
open CircuitEncoding
attribute [local irreducible] Prints Computes

structure Atom (n : ℕ) where
  test : Circuit (Fin n)
  no : Word
  yes : Word
def Atom.file {n : ℕ} (a : Atom n) := pair (ExplicitFile.word a.test) (pair a.no a.yes)
def Atom.value {n : ℕ} (a : Atom n) (x : Fin n→Bool) := if a.test.eval x then a.yes else a.no
structure Trial where
  n : ℕ
  atom : Atom n
  input : Fin n→Bool
def Trial.source (t : Trial) := pair t.atom.file (List.ofFn t.input)
def Trial.answer (t : Trial) := t.atom.value t.input

theorem atom_file : Prints Trial.source Trial.answer := by
  let s:=Trial.source
  have test:Prints s (fun t=>ExplicitFile.word t.atom.test):=(copy s).first.first
  have bits:Prints s (fun t=>List.ofFn t.input):=(copy s).second
  have result:Flag s (fun t=>t.atom.test.eval t.input):=
    (test.both bits).then_ (BinaryModulus.Physical.Predicate.original.reindex
      (fun t:Trial=>(⟨t.n,t.atom.test,t.input⟩:BinaryModulus.Physical.Predicate.Evaluation)))
  exact NativeDfsLeaf.MaskFile.choose result (copy s).first.second.second (copy s).first.second.first

structure Program where
  ports : ℕ
  hidden : ℕ
  factors : ℕ
  atoms : Fin factors→Atom (ports+hidden)
  input : Fin ports→Bool
def Program.rows (p : Program) := List.ofFn (fun j=>(p.atoms j).file)
def Program.data (p : Program) := pair (List.ofFn p.input) (FoldFiles.frames p.rows)
structure Query where
  program : Program
  privateBits : Fin program.hidden→Bool
  index : Fin program.factors
def Query.key (q : Query) := pair (pair q.program.data (List.ofFn q.privateBits)) (tally q.index.val)
def Query.assignment (q : Query) := Fin.append q.program.input q.privateBits
def Query.trial (q : Query) : Trial :=
  ⟨q.program.ports+q.program.hidden,q.program.atoms q.index,q.assignment⟩
def Query.answer (q : Query) := q.trial.answer

theorem selected_record : Prints Query.key (fun q=>(q.program.atoms q.index).file) := by
  let s:=Query.key
  have rows:Prints s (fun q=>FoldFiles.frames q.program.rows):=(copy s).first.first.second
  let at_ (q : Query) : Fin q.program.rows.length := ⟨q.index.val,by simp [Program.rows]⟩
  have idx:Num s (fun q=>(at_ q).val):=(copy s).second
  apply (item rows at_ idx).congr
  intro q;simp [Program.rows,at_]

theorem all_inputs : Prints Query.key (fun q=>List.ofFn q.assignment) := by
  let s:=Query.key
  have ports:Prints s (fun q=>List.ofFn q.program.input):=(copy s).first.first.first
  have hidden:Prints s (fun q=>List.ofFn q.privateBits):=(copy s).first.second
  exact (ports.append hidden).congr (fun q=>(List.ofFn_fin_append q.program.input q.privateBits).symm)

theorem callback : Prints Query.key Query.answer :=
  (selected_record.both all_inputs).then_ (atom_file.reindex Query.trial)

end Paper7.NormalBarrier.OwnedEntryFile
#print axioms Paper7.NormalBarrier.OwnedEntryFile.callback
