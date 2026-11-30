import Paper7.QuantumKernelRequest
import Paper7.NativeDfsRootFrame

/-! Print the exact seven-field standard D1 root request at every
requested precision and jet length, retaining the original quantum
source inside the physically built local descriptor. -/
set_option maxRecDepth 8192
noncomputable section
namespace Paper7.QuantumNativeRootFile
open QuantumKernelRequest QuantumLocalArchive NativeDfsControl.Files NativeDfsActive
structure Arguments where
  i:Source
  precision:ℕ
  jets:ℕ
def Arguments.file (a:Arguments):=pair (pair (tally a.precision) (tally a.jets)) a.i.source
def root (s:Bool) (a:Arguments):OriginalGraph:=
  ⟨edges s a.i,lefts s a.i,rights s a.i,le s a.i,re s a.i,fun _=>false,fun _=>false,edges s a.i,4,a.precision,a.jets,archive s a.i⟩
theorem printed (s:Bool):Prints Arguments.file (fun a=>(root s a).source):=by
  let src:=copy Arguments.file;let from_:=fun a:Arguments=>a.i
  have geo:=src.second.then_ ((QuantumRootGeometry.file s).reindex from_)
  have whole:Prints Arguments.file (fun a=>pair (tally (edges s a.i)) (pair (tally (lefts s a.i)) (pair (tally (rights s a.i)) (QuantumKernelRequest.geo s a.i)))):=
    geo.congr (fun a=>layout s a.i)
  have fields (j:Fin 7):Prints Arguments.file (fun a=>tally ((root s a).fields j)):=by
    fin_cases j
    · exact whole.first
    · exact whole.second.first
    · exact whole.second.second.first
    · exact whole.first
    · exact constant Arguments.file (tally 4)
    · exact src.first.first
    · exact src.first.second
  have desc:=src.second.then_ ((QuantumLocalArchive.built s).reindex from_)
  exact (tuple_written Arguments.file (fun a=>(root s a).fields) fields).both (whole.second.second.second.both desc)
theorem ordinary (s:Bool) (w ell:Source→ℕ) (pw:Prints QuantumMeasuredParameters.Input.source (fun a=>tally (w a)))
    (pe:Prints QuantumMeasuredParameters.Input.source (fun a=>tally (ell a))):
    Prints QuantumMeasuredParameters.Input.source (fun i=>(root s ⟨i,w i,ell i⟩).source):=by
  exact ((pw.both pe).both (copy QuantumMeasuredParameters.Input.source)).then_ ((printed s).reindex (fun i=>⟨i,w i,ell i⟩))
#print axioms printed
end Paper7.QuantumNativeRootFile
end
