import Paper7.NormalBarrierEntryDirectory
import Paper7.NormalBarrierOwnedEntrySum
import Paper7.DenseTaperedBatch

/-! One original entry evaluator handles every public field profile,
every original vertex and every supplied port assignment. The graph
request itself contains the program directory and literal field word. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionDirectory
open NativeDfsControl NativeDfsControl.Files NativeDfsExtension NativeDfsExtension.Leaf
open CircuitLanguages CircuitLanguages.Preparation CircuitEncoding
attribute [local irreducible] Prints Computes

structure Template (s : Use) where
  ports : ℕ
  hidden : ℕ
  factors : ℕ
  atoms : Fin factors→OwnedEntrySum.Atom s (ports+hidden)
def Template.file {s : Use} (p : Template s) : EntryDirectory.Template :=
  ⟨p.ports,p.hidden,p.factors,fun j=>(p.atoms j).file⟩
def Template.job {s : Use} (p : Template s) (bs : Word) : OwnedEntrySum.Job :=
  ⟨s,p.ports,p.hidden,p.factors,p.atoms,fun j=>bs[j.val]?.getD false⟩
structure Directory where
  ring : Use
  N : ℕ
  programs : Fin N→Template ring
def Directory.file (a : Directory) : EntryDirectory.Directory :=
  ⟨head a.ring,a.N,fun i=>(a.programs i).file⟩
def Directory.source (a : Directory) : Word:=a.file.source
structure Query where
  directory : Directory
  index : Fin directory.N
  width : ℕ
  fits : index.val<2^width
  bits : Word
def Query.file (a : Query) : EntryDirectory.Query :=
  ⟨a.directory.file,a.index,a.width,a.fits,a.bits⟩
def Query.source (a : Query) : Word:=a.file.source
def Query.job (a : Query) := (a.directory.programs a.index).job a.bits

theorem prepared : Prints Query.source (fun a=>a.job.source) :=
  (EntryDirectory.program_data.reindex Query.file).both
    ((EntryDirectory.context_.reindex Query.file).both
      ((EntryDirectory.factors.reindex Query.file).both (EntryDirectory.hidden.reindex Query.file)))

theorem timed : DensePacketRing.Timed Query.source (fun a=>a.job.answer)
    (fun a=>2^(a.directory.programs a.index).hidden+1) :=
  DensePacketRing.Timed.pre prepared (OwnedEntrySum.timed.reindex Query.job) (fun _=>Nat.succ_pos _)

end Paper7.NormalBarrier.ExtensionDirectory
#print axioms Paper7.NormalBarrier.ExtensionDirectory.prepared
#print axioms Paper7.NormalBarrier.ExtensionDirectory.timed
