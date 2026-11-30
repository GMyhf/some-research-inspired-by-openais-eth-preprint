import Paper7.NormalBarrierEntryDirectory
import Paper7.NormalBarrierOwnedTruncatedEntry
import Paper7.DenseTaperedBatch

/-! One original entry evaluator handles every original truncated-ring profile,
every original vertex and every supplied port assignment. The graph
request itself contains the program directory and original scale and truncation length. -/
noncomputable section
namespace Paper7.NormalBarrier.TruncatedDirectory
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation CircuitEncoding
attribute [local irreducible] Prints Computes

structure Template (s p ell : ℕ) where
  ports : ℕ
  hidden : ℕ
  factors : ℕ
  atoms : Fin factors→OwnedTruncatedEntry.Atom s p ell (ports+hidden)
def Template.file {s prec ell : ℕ} (p : Template s prec ell) : EntryDirectory.Template :=
  ⟨p.ports,p.hidden,p.factors,fun j=>(p.atoms j).file⟩
def Template.job {s prec ell : ℕ} (p : Template s prec ell) (bs : Word) : OwnedTruncatedEntry.Job :=
  ⟨s,prec,ell,p.ports,p.hidden,p.factors,p.atoms,fun j=>bs[j.val]?.getD false⟩
structure Directory where
  scale : ℕ
  precision : ℕ
  ell : ℕ
  N : ℕ
  programs : Fin N→Template scale precision ell
def Directory.file (a : Directory) : EntryDirectory.Directory :=
  ⟨pair (tally a.scale) (pair (tally a.precision) (tally a.ell)),a.N,fun i=>(a.programs i).file⟩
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
    ((EntryDirectory.context_.reindex Query.file).first.both
      ((EntryDirectory.context_.reindex Query.file).second.first.both
        ((EntryDirectory.context_.reindex Query.file).second.second.both
          ((EntryDirectory.factors.reindex Query.file).both (EntryDirectory.hidden.reindex Query.file)))))

theorem timed : DensePacketRing.Timed Query.source (fun a=>a.job.answer)
    (fun a=>2^(a.directory.programs a.index).hidden+1) :=
  DensePacketRing.Timed.pre prepared (OwnedTruncatedEntry.timed.reindex Query.job) (fun _=>Nat.succ_pos _)

end Paper7.NormalBarrier.TruncatedDirectory
#print axioms Paper7.NormalBarrier.TruncatedDirectory.prepared
#print axioms Paper7.NormalBarrier.TruncatedDirectory.timed
