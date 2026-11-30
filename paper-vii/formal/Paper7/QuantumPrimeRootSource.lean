import Paper7.QuantumPrimeHeaders
import Paper7.QuantumNativeRootFile
import Paper7.NativeDfsFileTerms

noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumKernelPrime QuantumKernelRequest QuantumLocalArchive QuantumGates QuantumFrontier QuantumCircuit
open NativeDfsControl.Files NativeDfsActive NativeIntegerPolynomial WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators Classical
def root (s:Bool) (j:Job):OriginalGraph:=
  let d:=original s j
  ⟨edges s j.i,lefts s j.i,rights s j.i,le s j.i,re s j.i,fun _=>false,fun _=>false,max 4 (edges s j.i),4,d.p,d.ell,descriptor s d j.i⟩
theorem printed (s:Bool):Prints Job.file (fun j=>(root s j).source):=by
  let src:=copy Job.file;let hdr:=data_ s
  have params (j:Fin 4):Prints Job.file (fun x=>tally ((original s x).fields j)):=hdr.then_ (tuple_field (fun x=> (original s x).fields) j)
  have whole:Prints Job.file (fun j=>pair (tally (edges s j.i)) (pair (tally (lefts s j.i)) (pair (tally (rights s j.i)) (geo s j.i)))):=
    (src.second.then_ ((QuantumRootGeometry.file s).reindex Job.i)).congr (fun j=>layout s j.i)
  let es:=fun (j:Job) (_:Fin 1)=>edges s j.i
  let t:Term 1:=(Term.var 0).plus ((Term.constant 4).minus (.var 0))
  have scale:Prints Job.file (fun j=>tally (max 4 (edges s j.i))):=by
    apply (term Job.file (by decide:1≤252) es (fun _=>whole.first) t).congr
    intro j;congr 1;change edges s j.i+(4-edges s j.i)=max 4 (edges s j.i);omega
  have pars (j:Fin 7):Prints Job.file (fun x=>tally ((root s x).fields j)):=by
    fin_cases j
    · exact whole.first
    · exact whole.second.first
    · exact whole.second.second.first
    · exact scale
    · exact constant Job.file (tally 4)
    · exact params 1
    · exact params 2
  let desc:=hdr.both (src.second.then_ ((QuantumLocalArchive.built s).reindex Job.i))
  exact (tuple_written Job.file (fun x=>(root s x).fields) pars).both (whole.second.second.second.both desc)
theorem scale_valid (s:Bool) (j:Job):4≤(root s j).s ∧ (root s j).E≤(root s j).s:=⟨le_max_left _ _,le_max_right _ _⟩
theorem original_space (s:Bool):Computes Job.file (fun j=>(root s j).source):=(printed s).computes
#print axioms printed
end Paper7.QuantumPrimeRoot
end
