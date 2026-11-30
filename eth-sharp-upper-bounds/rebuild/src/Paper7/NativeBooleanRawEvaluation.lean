import Paper7.NativeArithmeticHandoffCost
import Paper7.NativeArithmeticHandoffRawMedia
import Paper7.NativeBooleanEvaluationOutput

/-! A single fixed ordinary bit machine starts on the original unary-
reference arithmetic description and the original Boolean input.
It exports all w answer bits, including the empty word at precision zero. -/
namespace Paper7.NativeBoolean.Evaluation
open WordSimulation WordSimulation.MultiTape NativeArithmeticFile Handoff NativeBinary FinitePrecision

def rawEvaluator:=Handoff.fullMachine exporter
def rawInput (D : Description) (x : Fin D.inputs→Bool):=Handoff.start exporter D (List.ofFn x)

theorem original_uniform : ∃C d : ℕ,∀(D : Description) (x : Fin D.inputs→Bool),Valid (base D.inputs) D.body→
    ∃t,t≤C*(D.write.length+1)^d ∧ let R:=MultiTape.run rawEvaluator (rawInput D x) t
      view (fun z=>R.tape (Handoff.dataLane exporter) z 0) 0 D.precision=
        encode D.precision (NativeBoolean.run D.body (initial (R:=FinitePrecision.Word D.precision) (inputPorts D.inputs) x) 0) ∧
      rawEvaluator.table.get (code (MultiTape.read R))=none:=by
  obtain ⟨C,d,works⟩:=Handoff.physical exporter
  refine ⟨C,d,?_⟩;intro D x legal
  obtain ⟨t,ht,mem,stop⟩:=works D (List.ofFn x) (by simp)
  refine ⟨t,ht,?_,stop⟩
  change view (fun z=>(MultiTape.run (Handoff.fullMachine exporter) (Handoff.start exporter D (List.ofFn x)) t).tape (Handoff.dataLane exporter) z 0) 0 D.precision=_
  rw [funext mem,exporter_rows]
  exact exported D.precision D.inputs D.body x legal

end Paper7.NativeBoolean.Evaluation
#print axioms Paper7.NativeBoolean.Evaluation.original_uniform
