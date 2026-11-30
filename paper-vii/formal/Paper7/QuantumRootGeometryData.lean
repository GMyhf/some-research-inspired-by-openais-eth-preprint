import Paper7.QuantumMeasuredParameters
import Paper7.QuantumLocalSpinSource
import Paper7.QuantumOriginalGeometryFile

/-! Construct the native root size words and its complete compact
geometry from the original input. D1 can subsequently route an actual
combined vertex ID to either of the two derived numeric namespaces. -/
noncomputable section
namespace Paper7.QuantumRootGeometry
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumMeasuredParameters QuantumRawEdgeRows
open NativeDfsControl.Files NativeGraphTrial NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
abbrev Q:=QuantumMeasuredParameters.Input
def wires:Term 4:=((index:Term 2).up).up
def gates:Term 4:=(index:Term 3).up
def free:Term 4:=index
def per:Term 4:=((Term.constant 3).times gates).plus wires
def ecount (both:Bool):Term 4:=if both then ((Term.constant 8).times gates).plus ((Term.constant 2).times free) else (Term.constant 4).times gates
def left (both:Bool):Term 4:=if both then (per.plus per).plus free else per
def right (both:Bool):Term 4:=if both then per.plus per else per
theorem measured (i:Q):wires.eval i.env=i.n ∧ gates.eval i.env=stages i.gs ∧ free.eval i.env=opens i.gs i.J:=by
  simp only [wires,gates,free,QuantumMeasuredParameters.Input.env,Term.lifted,index_value,true_and]
theorem values_ (i:Q):
    (ecount false).eval i.env=base i.gs ∧ (ecount true).eval i.env=span i.gs i.J ∧
    (left false).eval i.env=(list_ i.gs i.x i.z).length ∧ (right false).eval i.env=(list_ i.gs i.x i.z).length ∧
    (left true).eval i.env=Lcount i.gs i.x i.z i.J ∧ (right true).eval i.env=Rcount i.gs i.x i.z:=by
  obtain ⟨n,g,f⟩:=measured i
  simp only [ecount,left,right,per,Bool.false_eq_true,↓reduceIte,Term.plus,Term.times_value,Term.eval,Bin.eval,n,g,f,
    QuantumDoubledNames.base,span,Lcount,Rcount,count_,nodes,true_and,and_true];omega
theorem sizes (both:Bool):Prints QuantumMeasuredParameters.Input.source (fun i=>tally ((ecount both).eval i.env)) ∧
    Prints QuantumMeasuredParameters.Input.source (fun i=>tally ((left both).eval i.env)) ∧ Prints QuantumMeasuredParameters.Input.source (fun i=>tally ((right both).eval i.env)):=by
  refine ⟨number _ ?_,number _ ?_,number _ ?_⟩ <;>intro i <;>obtain ⟨n,g,f⟩:=measured i <;>
    obtain ⟨nb,gb,fb⟩:=bound_ i <;>cases both <;>
    simp only [ecount,left,right,per,Bool.false_eq_true,↓reduceIte,Term.plus,Term.times_value,Term.eval,Bin.eval,n,g,f] <;>
    change _≤32*(i.source.length+1) <;>omega
def old (i:Q):=rawEdges (endpoint i.gs i.x i.z true) (endpoint i.gs i.x i.z false) (fun _=>false) (fun _=>false)
def double (i:Q):=rawEdges (Lname i.gs i.x i.z i.J) (Rname i.gs i.x i.z i.J) (fun _=>false) (fun _=>false)
theorem bytes_:Prints QuantumMeasuredParameters.Input.source old ∧ Prints QuantumMeasuredParameters.Input.source double:=by
  have raw:Prints QuantumMeasuredParameters.Input.source (fun i=>QuantumCircuitFile.write i.gs i.x i.z):=(copy QuantumMeasuredParameters.Input.source).second
  obtain ⟨A,o,f,P,e,runs,prints⟩:=QuantumOriginalGeometry.binary_file
  obtain ⟨B,p,h,C,d,cost,out⟩:=QuantumDoubledGeometry.binary_file
  constructor
  · apply raw.then_;exact ⟨A,o,f,P,e,runs,fun i=>(Fields.word_bits _).symm.trans (congrArg Fields.word (prints _ i.gs i.x i.z))⟩
  · exact ⟨B,p,h,C,d,cost,fun i=>(Fields.word_bits _).symm.trans (congrArg Fields.word (out _ i.gs i.x i.z i.J))⟩
def root (both:Bool) (i:Q):=pair (tally ((ecount both).eval i.env)) (pair (tally ((left both).eval i.env))
  (pair (tally ((right both).eval i.env)) (if both then double i else old i)))
theorem file (both:Bool):Prints QuantumMeasuredParameters.Input.source (root both):=by
  have b:=sizes both;have geo:Prints QuantumMeasuredParameters.Input.source (fun i=>if both then double i else old i):=by cases both <;>first | exact bytes_.1 | exact bytes_.2
  exact b.1.both (b.2.1.both (b.2.2.both geo))
#print axioms file
end Paper7.QuantumRootGeometry
end
