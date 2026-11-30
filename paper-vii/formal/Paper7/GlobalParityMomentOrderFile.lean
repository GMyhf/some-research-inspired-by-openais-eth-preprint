import Paper7.GlobalParityMomentMatrixInput

/-! For each tested order the actual unsigned bits of the principal
matrix are serialized in Bareiss row order. The fixed ordinary
determinant machine returns one bit for this order. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl NativeDfsControl.Files NativeGraphFrame WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem frame_data {α:Type} (a:α→Word) (hk:k≤252) (ns:α→Fin k→ℕ) (x:α→Word)
    (fields:∀j,Prints a (fun i=>tally (ns i j))) (data:Computes a x):
    Computes a (fun i=>Fields.bits (RawFamily.binarySource hk (ns i) (x i))):=by
  have head_:=emits_header a hk ns fields k le_rfl
  have body:=data.then_ (substitute x (fun b=>bytes hk (.payload b))).computes
  have last_:=constant a (bytes hk .end_)
  apply (head_.computes.append (body.append last_.computes)).congr;intro i
  simp only [RawFamily.binarySource,exact_bytes,RawFamily.file,List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.append_assoc]
theorem order_file:Computes Principal.file (fun p=>[p.regular]):=by
  have framed:Computes Principal.file (fun p=>Fields.bits p.job.src):=by
    apply frame_data _ (by decide:2≤252) (fun p=>p.job.ns) _ _ written_matrix
    intro r;fin_cases r;exact dimension_file;exact constant _ (tally 0)
  exact (framed.then_ (det_file.computes.reindex Principal.job)).congr (fun p=>congrArg (fun b=>[b]) (sign_ p))
#print axioms order_file
end Paper7.GlobalParityMoment
end
