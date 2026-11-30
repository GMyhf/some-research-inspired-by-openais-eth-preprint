import Paper7.QuantumKernelRequest
import Paper7.QuantumOriginalSampler

/-! From the actual query prefix and original gate record, issue the
true measured-source file. Preserve the input basis and chronological
gates, overwrite the output boundary, and construct the prefix mask. -/
noncomputable section
namespace Paper7.QuantumSamplingPrefix
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumOutputs
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
structure Input where
  n:ℕ
  gs:List (Gate n)
  x:Basis n
  old:Basis n
  coinPrefix:List Bool
  within:coinPrefix.length≤n
def Input.source (u:Input):=pair (write u.gs u.x u.old) u.coinPrefix
def Input.request (u:Input):QuantumMeasuredParameters.Input:=
  ⟨u.n,u.gs,u.x,boundary u.coinPrefix u.n,measured u.coinPrefix u.n⟩
def padded (w:List Bool) (n:ℕ):=w++List.replicate (n-w.length) false
theorem prefix_basis (w:List Bool) (n:ℕ) (cap:w.length≤n):List.ofFn (boundary w n)=padded w n:=by
  apply List.ext_getElem
  · simp only [padded,List.length_ofFn,List.length_append,List.length_replicate];omega
  · intro j lo hi;rw [List.getElem_ofFn];unfold padded boundary
    by_cases e:j<w.length
    · simp [e,List.getElem_append_left]
    · have after_:w.length≤j:=by omega
      simp [List.getElem_append_right after_,List.getElem?_eq_none after_]
theorem prefix_mask (w:List Bool) (n:ℕ) (cap:w.length≤n):
    QuantumMeasuredSource.bits (measured w n)=List.replicate w.length true++List.replicate (n-w.length) false:=by
  apply List.ext_getElem
  · simp only [QuantumMeasuredSource.bits,List.length_ofFn,List.length_append,List.length_replicate];omega
  · intro j lo hi;simp only [QuantumMeasuredSource.bits,List.getElem_ofFn,measured,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases e:j<w.length
    · rw [List.getElem_append_left (by simp [e])];simp [e]
    · rw [List.getElem_append_right (by simp;omega)];simp [e]
theorem format (gs:List (Gate n)) (x z:Basis n):write gs x z=pair (List.ofFn x) (List.ofFn z++gs.flatMap record):=by
  simp only [write,Counter.Tagged.pairWord,Fields.unary,List.length_ofFn,List.append_assoc]
theorem original:Prints Input.source (fun i=>i.request.source):=by
  let src:=copy Input.source;let raw:=src.first;let w:=src.second
  have outer:=raw.congr (fun i=>format i.gs i.x i.old)
  let x:=outer.first;let oldAndGates:=outer.second;let n:=x.length_
  have rest:Prints Input.source (fun i=>pair (List.ofFn i.old) (i.gs.flatMap record)):=by
    apply ((n.append (constant Input.source [false])).append oldAndGates).congr
    intro i;simp only [Counter.Tagged.pairWord,Fields.unary,tally,List.length_ofFn,List.append_assoc]
  let remainder:=(x.both w).then_ (difference _ _)
  have zeros:Prints Input.source (fun i=>List.replicate (i.n-i.coinPrefix.length) false):=by
    apply (remainder.then_ (substitute _ (fun _=>[false]))).congr
    intro i;change (tally ((List.ofFn i.x).length-i.coinPrefix.length)).flatMap (fun _=>[false])=_
    rw [List.length_ofFn,tally, List.flatMap_replicate];simp
  have z:Prints Input.source (fun i=>List.ofFn (boundary i.coinPrefix i.n)):=(w.append zeros).congr (fun i=>(prefix_basis i.coinPrefix i.n i.within).symm)
  have mask:Prints Input.source (fun i=>QuantumMeasuredSource.bits (measured i.coinPrefix i.n)):=
    (w.length_.append zeros).congr (fun i=>(prefix_mask i.coinPrefix i.n i.within).symm)
  have new_:Prints Input.source (fun i=>write i.gs i.x (boundary i.coinPrefix i.n)):=
    (x.both (z.append rest.second)).congr (fun i=>(format i.gs i.x _).symm)
  exact mask.both new_
#print axioms original
end Paper7.QuantumSamplingPrefix
end
