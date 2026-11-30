import Paper7.NativeDfsGraphPointRequest

noncomputable section
namespace Paper7.NativeDfsSchedule.Point
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeGraphMeasure NativeGraphTrial
open NativeDfsNetwork NativeDfsNetwork.Scan NativeMesh WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem child:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀E V H s δ j (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool)
    (t:Points (NativePrinted.exponent (s/δ).log2 j) (NativePrinted.levels (s/δ).log2 j)) (g:Fin 64),
    0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ)→(∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ)→
    let a:=NativePrinted.exponent (s/δ).log2 j;let nx:=NativePrinted.exponent (s/δ).log2 (j+1);let d:=layer t
    let r:=rowGroup x y d;let c:=colGroup x y d;let e:=childE x y r c g;let n:=childV r c g;let pk:=packets (graphTag x y a)
    f (RawFamily.binarySource (by decide:8≤252) (dims E V H s δ j t.val.val g.val) (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:4≤252) (NativeGraphMeasure.values e n pk nx) (childBytes x y d g) ∧
    8*e<E ∧ (∀v,Fintype.card {i:Fin e//leftID x y r c g i=v}≤degree s δ) ∧
      (∀p,Fintype.card {i:Fin e//rightID x y r c g (placement (graphTag x y a)) i=p}≤degree s δ):=by
  obtain ⟨D,p,F,C,e,setup,writes⟩:=graph_request
  obtain ⟨Q,q,J,A,b,out,step_⟩:=scheduled
  obtain ⟨K,k,clock⟩:=NativeGraphProgram.composed setup out
  refine ⟨call D p Q,Preparation.slot p q,J∘F,K,k,clock,?_⟩
  intro E V H s δ j x y Y X t g pos large active dl dr
  let v:=dims E V H s δ j t.val.val g.val
  have fit:δ≤s:=by by_contra h;rw [Nat.div_eq_of_lt (by omega:s<δ)] at large;change 6≤0 at large;omega
  have file_:=writes v x y Y X pos fit active (show 0<(s/δ).log2 by omega) t rfl
  obtain ⟨file',size,deg⟩:=step_ E V H s δ j x y Y X (layer t) g pos large active dl dr
  exact ⟨(congrArg J file_).trans file',size,deg⟩
end Paper7.NativeDfsSchedule.Point
#print axioms Paper7.NativeDfsSchedule.Point.child
