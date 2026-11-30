import Paper7.DegreeThreeOddHardness
import Paper7.DegreeThreeOddRecovery
import Paper7.NativeValueCountFP

/-! Binary-output #P hardness of the original odd-count, total-degree
three designated-endpoint problem, including the ordinary recovery
machine and its genuine bit-length cost. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.OddCore
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeValueOracle NativeDfsControl.Files
open PermissionBridgeOrdinary PermissionRepairVertices
open scoped Classical

def count (q:ArcQuery):ℕ:=
  PermissionCorePhysical.count (banned (MatrixArcs.arcs q.graph)) q.first q.second

structure Query where
  graph:ArcQuery
  distinct:graph.first≠graph.second
  degree:∀v,PermissionPureVertices.degree (MatrixArcs.arcs graph.graph) v≤3
  odd:Odd (count graph)

def Query.raw (q:Query):List Bool:=q.graph.raw
def Query.value (q:Query):ℕ:=count q.graph

theorem original {f:Input→ℕ} (hf:SharpP f):
    ∃a:Input→Query,Prints Fields.bits (fun x=>(a x).raw) ∧
      (∀x,(a x).value=2*f x+1) ∧
      Prints (fun x=>Fields.natField (a x).value) (fun x=>Fields.natField (f x)):=by
  obtain ⟨b,file,sem⟩:=Hardness.odd hf
  let a:Input→Query:=fun x=>⟨b x,(sem x).1,(sem x).2.1,(sem x).2.2.2.1⟩
  have exact_ (x:Input):(a x).value=2*f x+1:=(sem x).2.2.1
  refine ⟨a,file,exact_,?_⟩
  have input_:(fun x=>Fields.natField (a x).value)=(fun x=>Fields.natField (2*f x+1)):=
    funext (fun x=>congrArg Fields.natField (exact_ x))
  rw [input_]
  exact OddBinary.recovery.reindex f

theorem complete (counter:Prints Query.raw (fun q=>Fields.natField q.value)):
    CountsInFP:=by
  intro f hf
  obtain ⟨a,file,_,recover⟩:=original hf
  exact (file.then_ (counter.reindex a)).then_ recover

end Paper7.DegreeThreeHamiltonian.OddCore
#print axioms Paper7.DegreeThreeHamiltonian.OddCore.original
#print axioms Paper7.DegreeThreeHamiltonian.OddCore.complete
