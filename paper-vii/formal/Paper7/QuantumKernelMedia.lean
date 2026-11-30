import Paper7.QuantumKernelPortWords
import Paper7.QuantumGateInventoryFile

/-! Build the local lookup medium from the actual D1 root request. All sizes
are counted from the printed files or their gate and incidence headers. -/
set_option maxRecDepth 16384
noncomputable section
namespace Paper7.QuantumKernelRequest
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumLocalArchive
open NativeDfsControl.Files NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def Query.mask (q:Query s):=QuantumMeasuredSource.bits q.i.J
def Query.ports (q:Query s):=List.ofFn (q.full (!q.isLeft))
def Query.medium (q:Query s):=ranks q.i++(q.mask++(q.ports++(matrices q.i++gates q.i)))
def Query.env (q:Query s):Fin 10→ℕ:=![length q.i,q.i.n,stages q.i.gs,opens q.i.gs q.i.J,
    (ranks q.i).length,edges s q.i,(matrices q.i).length,q.i.gs.length,q.address.val,(gates q.i).length]
def Query.frame (q:Query s):=RawFamily.binarySource (by decide:10≤252) q.env q.medium
theorem prepared_files (s:Bool):
    Prints (Query.source (s:=s)) Query.medium ∧
    ∀j:Fin 10,Prints (Query.source (s:=s)) (fun q=>tally (q.env j)):=by
  let src:=Query.source (s:=s);let local_:=copy src
  let measured:=local_.first.first;let raw_:=measured.second;let mask:=measured.first
  let archive_:=local_.first.second.second;let r:=archive_.first;let m:=archive_.second.first;let g:=archive_.second.second
  let Q:=fun q:Query s=>q.i
  have n:Prints src (fun q=>tally q.i.n):=mask.length_.congr (fun q=>congrArg tally (List.length_ofFn))
  have a:Prints src (fun q=>tally (stages q.i.gs)):=by
    apply measured.then_
    apply ((QuantumMeasuredParameters.number QuantumRootGeometry.gates (fun i=>by
      rw [(QuantumRootGeometry.measured i).2.1];have h:stages i.gs≤ i.source.length:=(QuantumMeasuredParameters.bound_ i).2.1
      change _≤32*(i.source.length+1);omega)).reindex Q).congr
    intro q;exact congrArg tally (QuantumRootGeometry.measured q.i).2.1
  have b:Prints src (fun q=>tally (opens q.i.gs q.i.J)):=by
    apply measured.then_
    apply ((QuantumMeasuredParameters.number QuantumRootGeometry.free (fun i=>by
      rw [(QuantumRootGeometry.measured i).2.2];obtain ⟨x,_,y⟩:=QuantumMeasuredParameters.bound_ i
      change _≤32*(i.source.length+1);omega)).reindex Q).congr
    intro q;exact congrArg tally (QuantumRootGeometry.measured q.i).2.2
  refine ⟨r.append (mask.append ((original s).append (m.append g))),?_⟩
  intro j;fin_cases j
  · exact raw_.length_
  · exact n
  · exact a
  · exact b
  · exact r.length_
  · exact (root s).first
  · exact m.length_
  · exact raw_.then_ (QuantumGateInventory.occurrences.1.reindex Q)
  · exact ordinal s
  · exact g.length_
theorem framed (s:Bool):Prints (Query.source (s:=s)) (fun q=>Fields.bits q.frame):=by
  obtain ⟨p,h⟩:=prepared_files s
  exact frame _ (by decide:10≤252) Query.env Query.medium h p
#print axioms framed
end Paper7.QuantumKernelRequest
end
