import Paper7.NormalBarrierExtensionNetwork
import Paper7.NormalBarrierOwnedTemplateFiles
import Paper7.NormalBarrierFieldPreprocessing
import Paper7.NativeDfsExtensionArchiveBudget
/-! The common owner-directory writer specializes to the original extension.
Its only model data are the given Boolean DAGs and owner names. The trial
input supplies the sampled field coordinates, and the actual field search
produces the modulus and both complete constant registers. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsExtension NativeDfsExtension.Leaf
open NativeDfsActive CircuitLanguages CircuitLanguages.Preparation CircuitEncoding
open OwnedTemplateFiles QuotientRecovery WordClass.Physical
attribute [local irreducible] Prints

def Source.layout (a:Source) (z:Fin a.width→a.K):Layout:=
  ⟨head a.use,block a.use 0,block a.use 1,a.graph.V+a.graph.H,a.site,a.width,a.mark,fun j=>block a.use (a.weight z j)⟩

theorem Source.mark_file (a:Source) (z:Fin a.width→a.K) (i:Site a.graph) (j:Fin a.width):
    (a.layout z).marked i j=(((a.template z i).atoms j.succ).file).file:=by
  by_cases eq_:a.owner j=i
  · subst i;simp [Layout.marked,Source.layout,Source.mark,Source.template,Source.testAt,atom,OwnedEntrySum.Atom.file,OwnedEntryFile.Atom.file]
  · have ne:(a.owner j).val≠i.val:=fun eq=>eq_ (Fin.ext eq)
    simp [Layout.marked,Source.layout,Source.mark,Source.site,Source.template,Source.testAt,atom,OwnedEntrySum.Atom.file,OwnedEntryFile.Atom.file,eq_,ne]

theorem Source.vertex_file (a:Source) (z:Fin a.width→a.K) (i:Site a.graph):
    (a.layout z).vertex i=((a.template z i).file).file:=by
  change pair _ (pair _ (pair _ (pair _ (table ((a.layout z).marked i))))) =
    pair _ (pair _ (pair _ (FoldFiles.frames (List.ofFn (fun j=>(((a.template z i).atoms j).file).file)))))
  rw [List.ofFn_succ]
  change pair _ (pair _ (pair _ (pair _ (table ((a.layout z).marked i))))) =
    pair _ (pair _ (pair _ (pair _ (table (fun j=>(((a.template z i).atoms j.succ).file).file)))))
  rw [show (a.layout z).marked i=(fun j=>(((a.template z i).atoms j.succ).file).file) from funext (a.mark_file z i)]
  rfl

theorem Source.directory_file (a:Source) (z:Fin a.width→a.K):
    (a.layout z).directory=(a.physical z).directory.source:=by
  change pair _ (table (a.layout z).vertex)=pair _ (table (fun i=>((a.template z i).file).file))
  rw [show (a.layout z).vertex=(fun i=>((a.template z i).file).file) from funext (a.vertex_file z)]
  rfl

structure Trial where
  host:Source
  z:Fin host.width→host.K
def Trial.point (q:Trial):=table (fun j=>(FieldModulus.encoding q.host.n).code (q.z j))
def Trial.file (q:Trial):=pair q.host.raw q.point
def Trial.env (q:Trial):FieldParameters.Input:=⟨q.host.graph.s,q.host.width⟩
def Trial.layout (q:Trial):=q.host.layout q.z

theorem Trial.modulus:Prints Trial.file (fun q=>q.host.use.field.bytes):=by
  let src:=Trial.file
  have graph:Prints src (fun q=>q.host.base.source):=(copy src).first.first
  have scale:Num src (fun q=>q.host.graph.s):=graph.then_ ((OriginalGraph.field 3).reindex (fun q:Trial=>q.host.base))
  have width:Num src (fun q=>q.host.width):=count (fun q:Trial=>OwnedTemplateFiles.Mark.file ∘ q.host.mark) (copy src).first.second.second
  have args:Prints src (FieldParameters.Input.source ∘ Trial.env):=scale.both width
  exact (args.then_ (FieldParameters.preprocessing.reindex Trial.env)).congr (fun q=>(selected_bytes q.host.n).symm)

theorem Trial.raw_layout:Prints Trial.file (Layout.source ∘ Trial.layout):=by
  have env:Prints Trial.file (Use.source ∘ (fun q:Trial=>q.host.use)):=(constant _ (tally 1)).both Trial.modulus
  have zero:=env.then_ ((constant_register false).reindex (fun q:Trial=>q.host.use))
  have one:=env.then_ ((constant_register true).reindex (fun q:Trial=>q.host.use))
  have weights:Prints Trial.file (fun q=>table (fun j=>block q.host.use (q.host.weight q.z j))):=by
    apply (copy Trial.file).second.congr;intro q;apply congrArg table;funext j
    have eq:=FieldBridge.complete_bytes q.host.n ((FieldBridge.literal q.host.n).symm (q.z j))
    rw [RingEquiv.apply_symm_apply] at eq
    exact eq.symm
  exact (env.both (zero.both one)).both ((copy Trial.file).first.second.both weights)

theorem Trial.directory:Prints Trial.file (fun q=>(q.host.physical q.z).directory.source):=
  (raw_layout.then_ (print_directory.reindex Trial.layout)).congr (fun q=>q.host.directory_file q.z)

theorem Trial.prepared:Prints Trial.file (fun q=>(q.host.physical q.z).input.source):=by
  have base:Prints Trial.file (fun q=>q.host.base.source):=(copy Trial.file).first.first
  exact Trial.modulus.both (base.first.both (base.second.first.both Trial.directory))
end Paper7.NormalBarrier.ExtensionNetwork
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Trial.prepared
