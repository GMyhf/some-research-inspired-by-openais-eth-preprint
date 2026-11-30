import Paper7.DegreeThreePlaneAddressPhase
import Paper7.DegreeThreePlaneAddressStep
import Paper7.DegreeThreePlaneTraceMatrix

/-! On just the dimensions and one-hot occurrence table, an ordinary machine
writes the adjacency file of the very same named plane graph as the
geometric and counting constructions, with all deleted slots accounted for. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open PlaneDrawing.Numeric Physical NativeDfsControl NativeDfsControl.Files
open scoped Classical
attribute [local irreducible] Computes Prints
theorem trace_prefix (p:Input) (t:ℕ) (room:t≤Compiler.count p):
    Trace.schedule (base p.n p.m) Occurrence.target (labels p t)=(old p t).reverse.flatMap (sourcePhase p):=by
  induction t with
  | zero=>simp [labels_nil,old,Trace.schedule]
  | succ t ih=>
    let j:A p:=⟨t,room⟩
    rw [labels_succ j,old_succ j,Trace.schedule,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      ih (Nat.le_of_succ_le room)]
    exact congrArg (fun xs=>(old p t).reverse.flatMap (sourcePhase p)++xs) (phase_eq j (fits_all p t (Nat.le_of_succ_le room)))
theorem original_ops (p:Input):SourceAddress.ops p=Trace.originalOps p.T:=by
  rw [eval_ops,Trace.originalOps,←labels_end p,trace_prefix p _ le_rfl]
  have len:(ordered p).length=Compiler.count p:=List.length_ofFn
  rw [old,List.reverse_reverse,←len,List.take_length]
theorem source_file:Computes Compiler.raw (fun p:Input=>(Trace.initialSource p.T).raw):=by
  have src:Computes Compiler.raw Compiler.raw:=(copy Compiler.raw).computes
  let dims:=fun p:Input=>(p.n,p.m)
  have hdr:Computes Compiler.raw (Initial.header∘dims):=src.first.both src.second.first
  have graph:=hdr.then_ (Initial.original.reindex dims)
  apply (graph.both SourceAddress.original).congr
  intro p;change pair _ (erase (SourceAddress.ops p))=pair _ (erase (Trace.originalOps p.T));rw [original_ops];rfl
theorem original:Computes Compiler.raw (fun p:Input=>(PlaneDrawing.Numeric.result p.T).allowed.raw):=
  source_file.then_ Trace.file
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.original_ops
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.original

