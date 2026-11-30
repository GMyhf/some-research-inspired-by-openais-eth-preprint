import Paper7.NormalBarrierBinaryPathRequests
import Paper7.NormalBarrierOwnedTruncatedMeaning
/-! The earlier Boolean predicates in the enlarged graph are the original
ordinary circuits. Select the DAG by its original vertex number, append
its actual private mask, and execute its own input file. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Prior
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeValueOracle
open WordClass.Physical ExtensionNetwork Fingerprint CircuitEncoding OwnedTemplateFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
theorem ports_size (g:OriginalGraph) (v:ExtensionNetwork.Site g) (ps:Local (ExtensionNetwork.endpoint g) v):
    (portWord g v ps).length=ports g v:=by
  revert ps;refine Fin.addCases (fun i ps=>?_) (fun j ps=>?_) v
  · simp only [portWord,ports,Fin.addCases_left,portTable,List.length_ofFn]
  · simp only [portWord,ports,Fin.addCases_right,portTable,List.length_ofFn]
theorem exact_word (n:ℕ) (s:Word) (h:s.length=n):List.ofFn (readBits n s)=s:=by
  subst n
  apply List.ext_getElem
  · exact List.length_ofFn
  · intro i _ h; simp only [List.getElem_ofFn,readBits,List.getElem?_eq_getElem h,Option.getD_some]
structure Cell where
  a:ExtensionNetwork.Source
  v:ExtensionNetwork.Site a.graph
  ps:Local (ExtensionNetwork.endpoint a.graph) v
  privateBits:Fin (a.hidden v)→Bool
def Cell.key (x:Cell):=pair x.a.raw (pair (tally x.v.val) (pair (portWord x.a.graph x.v x.ps) (List.ofFn x.privateBits)))
def Cell.request (x:Cell):=priorAsk x.a x.v x.ps x.privateBits
theorem actualDAG:Prints Cell.key (fun x=>ExplicitFile.word (x.a.accept x.v)):=by
  have table_:= (copy Cell.key).first.second.first
  have whole:=OwnedTemplateFiles.select (fun x:Cell=>OwnedTemplateFiles.Site.file∘x.a.site) table_ Cell.v (copy Cell.key).second.first
  exact whole.second.second
theorem request:Prints Cell.key (gateSource∘Cell.request):=by
  let p:=copy Cell.key
  apply (actualDAG.both (p.second.second.first.append p.second.second.second)).congr
  intro x
  change pair _ (_++_)=pair _ (List.ofFn (Fin.append _ _))
  rw [List.ofFn_fin_append,exact_word _ _ (ports_size ..)];rfl
theorem original:Prints Cell.key (fun x=>[x.a.model.table x.v x.ps x.privateBits]):=
  request.then_ (BinaryModulus.Physical.Predicate.original.reindex Cell.request)
end Paper7.NormalBarrier.BinaryPath.Prior
#print axioms Paper7.NormalBarrier.BinaryPath.Prior.original
