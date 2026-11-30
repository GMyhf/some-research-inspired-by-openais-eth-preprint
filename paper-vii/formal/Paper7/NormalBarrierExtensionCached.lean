import Paper7.NormalBarrierExtensionTemplate
import Paper7.NativeDfsWindowStorage
/-! Degree selection is paid once for a fixed original graph. Every new
point uses its complete stored input coordinates and the same already
computed modulus. This includes a point returned by the rejection sampler. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsExtension NativeDfsExtension.Leaf
open NativeDfsActive CircuitLanguages CircuitLanguages.Preparation OwnedTemplateFiles QuotientRecovery WordClass.Physical
attribute [local irreducible] Prints

def Source.params (a:Source):FieldParameters.Input:=⟨a.graph.s,a.width⟩
def Source.cache (a:Source):=pair a.raw a.use.field.bytes
theorem Source.width_file:Num Source.raw Source.width:=
  count (fun a:Source=>OwnedTemplateFiles.Mark.file ∘ a.mark) (copy Source.raw).second.second
theorem Source.parameters:Prints Source.raw (FieldParameters.Input.source ∘ Source.params):=
  ((copy Source.raw).first.then_ ((OriginalGraph.field 3).reindex Source.base)).both Source.width_file
theorem Source.cache_file:Prints Source.raw Source.cache:=
  (copy Source.raw).both ((Source.parameters.then_ (FieldParameters.preprocessing.reindex Source.params)).congr
    (fun a=>(selected_bytes a.n).symm))
def Trial.cached (q:Trial):=pair q.host.cache q.point

theorem Trial.from_cache:Prints Trial.cached (fun q=>(q.host.physical q.z).input.source):=by
  let src:=Trial.cached
  have raw:Prints src (fun q=>q.host.raw):=(copy src).first.first
  have mod_:Prints src (fun q=>q.host.use.field.bytes):=(copy src).first.second
  have env:Prints src (Use.source ∘ (fun q:Trial=>q.host.use)):=(constant _ (tally 1)).both mod_
  have zero:=env.then_ ((constant_register false).reindex (fun q:Trial=>q.host.use))
  have one:=env.then_ ((constant_register true).reindex (fun q:Trial=>q.host.use))
  have weights:Prints src (fun q=>table (fun j=>block q.host.use (q.host.weight q.z j))):=by
    apply (copy src).second.congr;intro q;apply congrArg table;funext j
    have eq:=FieldBridge.complete_bytes q.host.n ((FieldBridge.literal q.host.n).symm (q.z j))
    rw [RingEquiv.apply_symm_apply] at eq
    exact eq.symm
  have sheet:Prints src (Layout.source ∘ Trial.layout):=(env.both (zero.both one)).both (raw.second.both weights)
  have directory:Prints src (fun q=>(q.host.physical q.z).directory.source):=
    (sheet.then_ (print_directory.reindex Trial.layout)).congr (fun q=>q.host.directory_file q.z)
  exact mod_.both (raw.first.first.both (raw.first.second.first.both directory))

theorem Trial.input_bits (q:Trial):q.file.length=2*q.host.raw.length+q.host.width*(2*FieldParameters.degree q.host.graph.s q.host.width+1)+1:=by
  rw [Trial.file,NativeDfsLeaf.Product.pair_size]
  have size: q.point.length=q.host.width*(2*(q.host.n+1)+1):=(FieldModulus.encoding q.host.n).row_bytes q.z
  rw [size,show q.host.n+1=FieldParameters.degree q.host.graph.s q.host.width from Nat.sub_add_cancel (FieldParameters.positive ..)]

theorem Trial.successful_seed {r:ℕ} (q:Trial) (t:Sampling.Seed (K:=q.host.K) q.host.width r)
    (success:∀i,Sampling.first (t i)=some (q.z i)):
    FoldFiles.frames (List.ofFn (fun i=>(FieldModulus.encoding q.host.n).word (Sampling.first (t i))))=q.point:=by
  simp only [success];rfl

theorem Trial.polynomial_input:∃A d:ℕ,∀q:Trial,q.file.length≤A*(q.host.raw.length+1)^d:=by
  let N:=fun q:Trial=>q.host.raw.length
  have w:Storage.Small N (fun q:Trial=>q.host.width):=Storage.Small.measured (Storage.Small.same N) (Source.width_file.reindex Trial.host)
  have e:Storage.Small N (fun q:Trial=>FieldParameters.degree q.host.graph.s q.host.width):=
    Storage.Small.measured (Storage.Small.same N) ((Source.parameters.then_ (FieldParameters.degree_file.reindex Source.params)).reindex Trial.host)
  have bound:=(((Storage.Small.const N 2).mul (Storage.Small.same N)).add (w.mul (((Storage.Small.const N 2).mul e).add (Storage.Small.const N 1)))).add (Storage.Small.const N 1)
  obtain ⟨A,d,h⟩:=bound;exact ⟨A,d,fun q=>(q.input_bits).le.trans (h q)⟩
end Paper7.NormalBarrier.ExtensionNetwork
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Trial.from_cache
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Trial.polynomial_input
