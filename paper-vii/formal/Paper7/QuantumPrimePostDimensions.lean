import Paper7.QuantumPrimeRootSource
import Paper7.QuantumPrimePolynomialReturn
import Paper7.CircuitBlocksD2PrimeController

/-! Compute all numerical fields for the signed CRT call and monic
return from one circuit and measurement file, including the exact
working width of the existing all-primes integer output machine. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumKernelRequest QuantumLocalArchive NativeDfsControl.Files
open CircuitBlocks.Boundary.Monomial WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
def zero (i:Source):Job:=⟨i,0⟩
def values (s:Bool) (i:Source):Fin 2→ℕ:=![radix s i,length_ s i]
theorem oldFiles (s:Bool):Prints QuantumMeasuredParameters.Input.source (fun i=>tally (radix s i)) ∧
    Prints QuantumMeasuredParameters.Input.source (fun i=>tally (length_ s i)):=by
  let src:=QuantumMeasuredParameters.Input.source
  let job:=(constant src (tally 0)).both (copy src)
  have dt:=job.then_ ((data_ s).reindex zero)
  have rb:=dt.then_ (tuple_field (fun i=>(original s (zero i)).fields) 0)
  have r:Prints src (fun i=>tally (radix s i)):=rb.then_ (predecessor (radix s))
  have whole:=(QuantumRootGeometry.file s).congr (layout s)
  have nv:Prints src (fun i=>tally (nodes s i)):=by
    cases s with
    | false=>exact whole.second.first
    | true=>
      exact (whole.second.first.tallyAdd whole.second.second.first).congr (fun i=>congrArg tally (counts i).2.symm)
  exact ⟨r,((nv.tallyTimes 3).tallyAdd (constant src (tally 1))).congr (fun i=>congrArg tally (by change 3*nodes s i+1=nodes s i*3+1;omega))⟩
def wT:Term 2:=((.var 0:Term 2).plus ((.var 1:Term 2).times (.constant 2))).plus (.constant 2)
def bT:Term 2:=(.var 1:Term 2).times ((.var 0:Term 2).plus (.constant 1))
def crtT:Term 2:=let u:=bT.plus (.constant 2);let cap:=((Term.constant 16).times (u.times u)).plus (.constant 1)
  (cap.times cap).plus (.constant 1)
theorem dims_ (s:Bool):Prints QuantumMeasuredParameters.Input.source (fun i=>tally (wordWidth s i)) ∧
    Prints QuantumMeasuredParameters.Input.source (fun i=>tally (B s i)) ∧
    Prints QuantumMeasuredParameters.Input.source (fun i=>tally (NativeIntegerCRT.width (B s i))):=by
  let src:=QuantumMeasuredParameters.Input.source
  have z:=oldFiles s
  have field_ (j:Fin 2):Prints src (fun i=>tally (values s i j)):=by fin_cases j;exact z.1;exact z.2
  have fee:=term src (by decide:2≤252) (values s) field_
  refine ⟨(fee wT).congr ?_,(fee bT).congr ?_,(fee crtT).congr ?_⟩
  · intro i;congr 1;simp only [wT,Term.times_value,Term.plus,Term.eval,Bin.eval,values,Matrix.cons_val];rfl
  · intro i;congr 1;simp only [bT,Term.times_value,Term.plus,Term.eval,Bin.eval,values,Matrix.cons_val];rfl
  · intro i;congr 1;simp only [crtT,bT,Term.times_value,Term.plus,Term.eval,Bin.eval,values,Matrix.cons_val]
    unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap B;rw [pow_two,pow_two]
theorem outer (s:Bool):Prints QuantumMeasuredParameters.Input.source (fun i=>
    Fields.bits (Batch.original (B s i) (edges s i) (lefts s i) (rights s i) i.source)):=by
  let src:=QuantumMeasuredParameters.Input.source;let whole:=(QuantumRootGeometry.file s).congr (layout s)
  let ns:=fun i:Source=>Batch.commandArgs (B s i) (edges s i) (lefts s i) (rights s i) i.source.length
  have pars (j:Fin 5):Prints src (fun i=>tally (ns i j)):=by
    fin_cases j
    · exact (dims_ s).2.1
    · exact whole.first
    · exact whole.second.first
    · exact whole.second.second.first
    · exact (copy src).length_
  exact frame src (by decide:5≤252) ns _ pars (copy src)
#print axioms outer
end Paper7.QuantumPrimeRoot
end
