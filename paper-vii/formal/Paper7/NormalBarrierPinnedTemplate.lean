import Paper7.NormalBarrierTruncatedPinned
import Paper7.NormalBarrierPinTemplateFiles

/-! The full positive-pin machine reads the ordinary source, the same
selected modulus, and one original bit number. It prepares the actual
pinned entries and returns all p bucket bits in their physical order. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.TruncatedNetwork
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive NativeDfsLeaf NativeDfsLeaf.RingFiles CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open OwnedTemplateFiles ExtensionNetwork Isolation QuotientRecovery OwnedLocals
attribute [local irreducible] Prints Computes

def Pin.source (a : Pin):Word:=pair a.trial.source (tally a.bit.val)
def Pin.layout (a : Pin):PinTemplateFiles.Input:=⟨a.trial.layout,a.bit.val⟩

theorem Pin.mark_file (a : Pin) (i : Site a.trial.host.graph) (j : Fin a.trial.host.width) :
    a.layout.marked i j=(((a.template i).atoms j.succ).file).file := by
  by_cases own:a.trial.host.owner j=i
  · subst i
    by_cases eq_:j=a.bit
    · subst j
      simp [PinTemplateFiles.Input.marked,Pin.layout,Trial.layout,Source.mark,Pin.template,Source.testAt,
        atom,OwnedTruncatedEntry.Atom.file,OwnedEntryFile.Atom.file]
    · have ne:j.val≠a.bit.val:=fun h=>eq_ (Fin.ext h)
      simp [PinTemplateFiles.Input.marked,Pin.layout,Trial.layout,Source.mark,Pin.template,Source.testAt,
        atom,OwnedTruncatedEntry.Atom.file,OwnedEntryFile.Atom.file,eq_,ne]
  · have ne:(a.trial.host.owner j).val≠i.val:=fun h=>own (Fin.ext h)
    simp [PinTemplateFiles.Input.marked,Pin.layout,Trial.layout,Source.mark,Source.site,Pin.template,Source.testAt,
      atom,OwnedTruncatedEntry.Atom.file,OwnedEntryFile.Atom.file,own,ne]

theorem Pin.vertex_file (a : Pin) (i : Site a.trial.host.graph) :
    a.layout.vertex i=((a.template i).file).file := by
  change pair _ (pair _ (pair _ (pair _ (table (a.layout.marked i))))) =
    pair _ (pair _ (pair _ (FoldFiles.frames (List.ofFn (fun j=>(((a.template i).atoms j).file).file)))))
  rw [List.ofFn_succ]
  change pair _ (pair _ (pair _ (pair _ (table (a.layout.marked i))))) =
    pair _ (pair _ (pair _ (pair _ (table (fun j=>(((a.template i).atoms j.succ).file).file)))))
  rw [show a.layout.marked i=(fun j=>(((a.template i).atoms j.succ).file).file) from funext (a.mark_file i)]
  rfl

theorem Pin.directory_file (a : Pin) : a.layout.directory=a.physical.directory.source := by
  change pair _ (table a.layout.vertex)=pair _ (table (fun i=>((a.template i).file).file))
  rw [show a.layout.vertex=(fun i=>((a.template i).file).file) from funext a.vertex_file]
  rfl

theorem Pin.directory : Prints Pin.source (fun a=>a.physical.directory.source) := by
  have layout:Prints Pin.source (PinTemplateFiles.Input.source ∘ Pin.layout):=
    ((copy Pin.source).first.then_ (Trial.raw_layout.reindex Pin.trial)).both (copy Pin.source).second
  exact (layout.then_ (PinTemplateFiles.ordinary.reindex Pin.layout)).congr Pin.directory_file

theorem Pin.prepared : Prints Pin.source (fun a=>a.physical.g.source) := by
  have previous:Prints Pin.source (fun a=>pair (tuple a.trial.base.fields)
      (pair a.trial.base.graph.raw a.trial.physical.directory.source)):=
    (copy Pin.source).first.then_ (Trial.prepared.reindex Pin.trial)
  apply (previous.first.both (previous.second.first.both Pin.directory)).congr
  intro a;rfl

structure Pinned (C : ℕ) where
  original : Ready C
  bit : Fin original.trial.host.width
def Pinned.pin (a : Pinned C):Pin:=⟨a.original.trial,a.bit⟩
def Pinned.source (a : Pinned C):Word:=a.pin.source
def Pinned.native (a : Pinned C):TruncatedDirectory.Ready C 1 where
  input:=a.pin.physical
  hidden:=a.original.hidden
  privateBound:=a.original.privateBound
  root:=⟨a.original.root.positive,a.original.root.degreeSize,by change 0<1;decide,by
    change 0<Isolation.width a.original.trial.host.width a.original.trial.prime
    unfold Isolation.width;omega,a.original.root.wire,a.original.root.left,a.original.root.right⟩
  cap:=by change 1≤1*(a.original.trial.host.graph.s+1);omega

def Pinned.gas (K : ℕ) (a : Pinned C):=a.original.gas K

theorem pinned_root (C : ℕ) : ∃K,DensePacketRing.Timed (Pinned.source (C:=C))
    (fun a=>BucketFile.coefficients (OwnedIsolation.rootVector (pin a.original.trial.host.model a.bit) a.original.trial.prime))
    (Pinned.gas K) := by
  obtain ⟨K,run_⟩:=TruncatedDirectory.ordinary C 1
  refine ⟨K,?_⟩
  apply (DensePacketRing.Timed.pre (Pin.prepared.reindex Pinned.pin) (run_.reindex Pinned.native)
    (fun a=>Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.original.trial.host.graph.s a.original.trial.host.graph.delta))).congr_
  intro a;exact a.pin.answer

def Pin.bucket (a : Pin):BucketFile.Input:=
  BucketFile.original (OwnedIsolation.rootVector (pin a.trial.host.model a.bit) a.trial.prime) a.trial.prime a.trial.positive

theorem pinned_bucket_return : Prints
    (fun a:Pin=>pair (BucketFile.coefficients (OwnedIsolation.rootVector (pin a.trial.host.model a.bit) a.trial.prime)) a.source)
    (fun a=>(BestRowFile.record (pin a.trial.host.model a.bit) a.trial.prime).bits) := by
  let src:=fun a:Pin=>pair (BucketFile.coefficients (OwnedIsolation.rootVector (pin a.trial.host.model a.bit) a.trial.prime)) a.source
  have input_:Prints src (fun a=>a.bucket.source):=(copy src).second.first.second.both (copy src).first
  apply (input_.then_ (BucketFile.row.reindex Pin.bucket)).congr
  intro a
  exact (BestRowFile.row (pin a.trial.host.model a.bit) a.trial.prime a.trial.positive).symm

theorem pinned_bucket (C : ℕ) : ∃K,DensePacketRing.Timed (Pinned.source (C:=C))
    (fun a=>(BestRowFile.record (pin a.original.trial.host.model a.bit) a.original.trial.prime).bits) (Pinned.gas K) := by
  obtain ⟨K,run_⟩:=pinned_root C
  exact ⟨K,run_.after (pinned_bucket_return.reindex Pinned.pin).computes
    (fun a=>Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.original.trial.host.graph.s a.original.trial.host.graph.delta))⟩

end Paper7.NormalBarrier.TruncatedNetwork
#print axioms Paper7.NormalBarrier.TruncatedNetwork.Pin.prepared
#print axioms Paper7.NormalBarrier.TruncatedNetwork.pinned_bucket
