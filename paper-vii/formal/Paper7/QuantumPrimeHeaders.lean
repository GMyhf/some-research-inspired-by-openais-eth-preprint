import Paper7.QuantumPrimeDimensions
import Paper7.QuantumGateInventoryFile
import Paper7.NativeDfsFileTerms

noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumKernelPrime QuantumKernelRequest QuantumLocalArchive QuantumGates QuantumFrontier QuantumCircuit
open NativeDfsControl.Files NativeIntegerPolynomial WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators Classical
/-- Print all public parameters from the measured prime request. -/
theorem data_ (s:Bool):Prints Job.file (fun j=>tuple (original s j).fields):=by
  let src:=copy Job.file;let body:=src.second
  have whole:Prints Job.file (fun j=>pair (tally (edges s j.i)) (pair (tally (lefts s j.i)) (pair (tally (rights s j.i)) (geo s j.i)))):=
    (body.then_ ((QuantumRootGeometry.file s).reindex Job.i)).congr (fun j=>layout s j.i)
  have fields (j:Fin 5):Prints Job.file (fun x=>tally (x.env s j)):=by
    fin_cases j
    · exact whole.first
    · exact whole.second.first
    · exact whole.second.second.first
    · exact body.second.then_ (QuantumGateInventory.occurrences.1.reindex Job.i)
    · exact src.first
  have ps (j:Fin 4):Prints Job.file (fun x=>tally ((original s x).fields j)):=by
    fin_cases j
    · exact (term Job.file (by decide:5≤252) (fun x=>x.env s) fields (radiusT s)).congr (fun x=>congrArg tally (radius_ s x))
    · exact (fields 0).tallyAdd (constant Job.file (tally 1))
    · exact (term Job.file (by decide:5≤252) (fun x=>x.env s) fields jetT).congr (fun x=>by simp only [jetT,Term.times_value,Term.plus,Term.minus,Term.eval,Bin.eval,Job.env,Matrix.cons_val];rfl)
    · exact src.first
  exact tuple_written Job.file (fun x=>(original s x).fields) ps
#print axioms data_
end Paper7.QuantumPrimeRoot
end
