import Paper7.NormalBarrierTruncatedNetwork
import Paper7.NormalBarrierBestRowMeaning

/-! The actual original Boolean file and one public modulus suffice to
prepare and run the sparse root. The ordinary return scans all V
coefficients and writes the real p-bit bucket record. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.TruncatedNetwork
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive NativeDfsLeaf NativeDfsLeaf.RingFiles CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open OwnedTemplateFiles ExtensionNetwork Isolation QuotientRecovery
attribute [local irreducible] Prints Computes

def Trial.source (a : Trial):Word:=pair a.host.raw (tally a.prime)
def Trial.layout (a : Trial):Layout:=
  ⟨a.env.context_,block a.host.graph.s 1 a.ell 0,block a.host.graph.s 1 a.ell 1,
    a.host.graph.V+a.host.graph.H,a.host.site,a.host.width,a.host.mark,
    fun j=>block a.host.graph.s 1 a.ell (a.env.weight j)⟩

theorem Trial.mark_file (a : Trial) (i : Site a.host.graph) (j : Fin a.host.width) :
    a.layout.marked i j=(((a.template i).atoms j.succ).file).file := by
  by_cases eq_:a.host.owner j=i
  · subst i;simp [Layout.marked,Trial.layout,Source.mark,Trial.template,Source.testAt,atom,OwnedTruncatedEntry.Atom.file,OwnedEntryFile.Atom.file]
  · have ne:(a.host.owner j).val≠i.val:=fun eq=>eq_ (Fin.ext eq)
    simp [Layout.marked,Trial.layout,Source.mark,Source.site,Trial.template,Source.testAt,atom,OwnedTruncatedEntry.Atom.file,OwnedEntryFile.Atom.file,eq_,ne]

theorem Trial.vertex_file (a : Trial) (i : Site a.host.graph) :
    a.layout.vertex i=((a.template i).file).file := by
  change pair _ (pair _ (pair _ (pair _ (table (a.layout.marked i))))) =
    pair _ (pair _ (pair _ (FoldFiles.frames (List.ofFn (fun j=>(((a.template i).atoms j).file).file)))))
  rw [List.ofFn_succ]
  change pair _ (pair _ (pair _ (pair _ (table (a.layout.marked i))))) =
    pair _ (pair _ (pair _ (pair _ (table (fun j=>(((a.template i).atoms j.succ).file).file)))))
  rw [show a.layout.marked i=(fun j=>(((a.template i).atoms j.succ).file).file) from funext (a.mark_file i)]
  rfl

theorem Trial.directory_file (a : Trial) : a.layout.directory=a.physical.directory.source := by
  change pair _ (table a.layout.vertex)=pair _ (table (fun i=>((a.template i).file).file))
  rw [show a.layout.vertex=(fun i=>((a.template i).file).file) from funext a.vertex_file]
  rfl

theorem Trial.environment : Prints Trial.source (WeightFile.Input.source ∘ Trial.env) := by
  have graph:Prints Trial.source (fun a=>a.host.base.source):=(copy Trial.source).first.first
  have scale:=graph.then_ ((OriginalGraph.field 3).reindex (fun a:Trial=>a.host.base))
  have width:Num Trial.source (fun a=>a.host.width):=
    count (fun a:Trial=>OwnedTemplateFiles.Mark.file ∘ a.host.mark) (copy Trial.source).first.second.second
  exact scale.both (width.both (copy Trial.source).second)

theorem Trial.raw_layout : Prints Trial.source (Layout.source ∘ Trial.layout) := by
  have context:=environment.then_ (WeightFile.context_.reindex Trial.env)
  have zero:=environment.then_ ((WeightFile.neutral false).reindex Trial.env)
  have one:=environment.then_ ((WeightFile.neutral true).reindex Trial.env)
  have weights:=environment.then_ (WeightFile.weights.reindex Trial.env)
  exact (context.both (zero.both one)).both ((copy Trial.source).first.second.both weights)

theorem Trial.directory : Prints Trial.source (fun a=>a.physical.directory.source):=
  (raw_layout.then_ (print_directory.reindex Trial.layout)).congr Trial.directory_file

theorem Trial.prepared : Prints Trial.source (fun a=>a.physical.g.source) := by
  have graph:Prints Trial.source (fun a=>a.host.base.source):=(copy Trial.source).first.first
  have n0:Num Trial.source (fun a=>a.host.graph.E):=graph.then_ ((OriginalGraph.field 0).reindex (fun a:Trial=>a.host.base))
  have n1:Num Trial.source (fun a=>a.host.graph.V):=graph.then_ ((OriginalGraph.field 1).reindex (fun a:Trial=>a.host.base))
  have n2:Num Trial.source (fun a=>a.host.graph.H):=graph.then_ ((OriginalGraph.field 2).reindex (fun a:Trial=>a.host.base))
  have n3:Num Trial.source (fun a=>a.host.graph.s):=graph.then_ ((OriginalGraph.field 3).reindex (fun a:Trial=>a.host.base))
  have n4:Num Trial.source (fun a=>a.host.graph.delta):=graph.then_ ((OriginalGraph.field 4).reindex (fun a:Trial=>a.host.base))
  have n5:Num Trial.source (fun _=>1):=constant _ (tally 1)
  have n6:Num Trial.source Trial.ell:=environment.then_ (WeightFile.ell.reindex Trial.env)
  let fs (a:Trial):Fin 7→ℕ:=![a.host.graph.E,a.host.graph.V,a.host.graph.H,a.host.graph.s,a.host.graph.delta,1,a.ell]
  have ns (j:Fin 7):Num Trial.source (fun a=>fs a j):=by
    fin_cases j
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
    · exact n6
  exact (tuple_written Trial.source fs ns).both (graph.second.first.both directory)

structure Ready (C : ℕ) where
  trial : Trial
  hidden : ℕ
  privateBound : ∀i,trial.host.hidden i≤hidden
  root : History.RootBounds trial.host.base C
def Ready.source (a : Ready C):=a.trial.source
def Ready.native (a : Ready C) : TruncatedDirectory.Ready C 1 where
  input:=a.trial.physical
  hidden:=a.hidden
  privateBound:=a.privateBound
  root:=⟨a.root.positive,a.root.degreeSize,by change 0<1;decide,by
    change 0<Isolation.width a.trial.host.width a.trial.prime
    unfold Isolation.width;omega,a.root.wire,a.root.left,a.root.right⟩
  cap:=by change 1≤1*(a.trial.host.graph.s+1);omega

def Ready.gas (K : ℕ) (a : Ready C):=(2^a.hidden+1)*D1Budget.rounded K a.trial.host.graph.s a.trial.host.graph.delta

theorem root_timed (C : ℕ) : ∃K,DensePacketRing.Timed (Ready.source (C:=C))
    (fun a=>BucketFile.coefficients (OwnedIsolation.rootVector a.trial.host.model a.trial.prime)) (Ready.gas K) := by
  obtain ⟨K,run_⟩:=TruncatedDirectory.ordinary C 1
  refine ⟨K,?_⟩
  apply (DensePacketRing.Timed.pre (Trial.prepared.reindex Ready.trial) (run_.reindex Ready.native)
    (fun a=>Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.trial.host.graph.s a.trial.host.graph.delta))).congr_
  intro a;exact a.trial.answer

def Trial.bucket (a : Trial):BucketFile.Input:=
  BucketFile.original (OwnedIsolation.rootVector a.host.model a.prime) a.prime a.positive

theorem bucket_return : Prints
    (fun a:Trial=>pair (BucketFile.coefficients (OwnedIsolation.rootVector a.host.model a.prime)) a.source)
    (fun a=>(BestRowFile.record a.host.model a.prime).file) := by
  let src:=fun a:Trial=>pair (BucketFile.coefficients (OwnedIsolation.rootVector a.host.model a.prime)) a.source
  have input_:Prints src (fun a=>a.bucket.source):=(copy src).second.second.both (copy src).first
  have bs:=input_.then_ (BucketFile.row.reindex Trial.bucket)
  apply ((copy src).second.second.both bs).congr
  intro a;apply congrArg (pair (tally a.prime))
  exact (BestRowFile.row a.host.model a.prime a.positive).symm

theorem bucket_timed (C : ℕ) : ∃K,DensePacketRing.Timed (Ready.source (C:=C))
    (fun a=>(BestRowFile.record a.trial.host.model a.trial.prime).file) (Ready.gas K) := by
  obtain ⟨K,run_⟩:=root_timed C
  exact ⟨K,run_.after (bucket_return.reindex Ready.trial).computes
    (fun a=>Nat.mul_pos (Nat.succ_pos _) (D1Budget.positive K a.trial.host.graph.s a.trial.host.graph.delta))⟩

end Paper7.NormalBarrier.TruncatedNetwork
#print axioms Paper7.NormalBarrier.TruncatedNetwork.Trial.prepared
#print axioms Paper7.NormalBarrier.TruncatedNetwork.bucket_timed
