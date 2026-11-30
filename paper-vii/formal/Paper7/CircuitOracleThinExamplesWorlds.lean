import Paper7.CircuitOracleThinExamplesMachines
import Paper7.CircuitOracleThinExamplesQuasipolynomial

/-! Each width obtains its own one oracle. The square-logarithm
example has a quasipolynomial clock for every fixed decision program
and every entire exact binary path count. -/
namespace Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
open Counter

theorem square_world :
    ∃R : Regime (Payload.scheme (growth square)),R.w=square ∧ (∀n,R.T n=2^(square n/4)) ∧
      let A:=(Payload.scheme (growth square)).oracle R.full
      (∀m : Payload.Program,Decided ExampleWidth.squareMachine A m ∧ Counted ExampleWidth.squareMachine A m ∧
        Quasi (ThinQuery.total ExampleWidth.squareMachine (SquareMachine.lead m none).length m.2.2.2) ∧
        Quasi (ThinCount.total ExampleWidth.squareMachine m)) ∧ Hard square A ∧
        ∃K,∀x : ReductionLanguages.Input,2^(Nat.sqrt (square x.1))≤(GatePrinter.output square x).1 ∧
          (GatePrinter.output square x).1≤2^(K*Nat.sqrt (square x.1)):=by
  obtain ⟨R,width,time_,run_,hard⟩:=full square_hypotheses ExampleWidth.squareMachine
  exact ⟨R,width,time_,fun m=>⟨(run_ m).1,(run_ m).2,quasi_clock _ m⟩,hard,square_size⟩

theorem exponential_world :
    ∃R : Regime (Payload.scheme (growth exponential)),R.w=exponential ∧ (∀n,R.T n=2^(exponential n/4)) ∧
      let A:=(Payload.scheme (growth exponential)).oracle R.full
      (∀m : Payload.Program,Decided ExampleWidth.exponentialMachine A m ∧ Counted ExampleWidth.exponentialMachine A m) ∧
        Hard exponential A ∧ ∃K,∀x : ReductionLanguages.Input,let w:=exponential x.1
          (GatePrinter.output exponential x).1≤2^(K*w.log2^2) ∧ 2^(K*w.log2^2)=w^(K*w.log2):=by
  obtain ⟨R,width,time_,run_,hard⟩:=full exponential_hypotheses ExampleWidth.exponentialMachine
  exact ⟨R,width,time_,run_,hard,root_size⟩

end Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples.square_world
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples.exponential_world
