import Paper7.NativeDfsScheduleRequest

/-! The current and successor exponents are computed inside the one
ordinary child constructor from the original root size, degree and
present depth. The raw incidence data have no layout records. -/
noncomputable section
namespace Paper7.NativeDfsSchedule
open NativeDfsNetwork.Scan (rowGroup colGroup)
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphCounter NativeBinary NativeDfsNetwork
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem scheduled:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀E V H s δ j (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool)
    (d:Fin (NativePrinted.exponent (s/δ).log2 j)) (g:Fin 64),0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ)→(∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ)→
    let a:=NativePrinted.exponent (s/δ).log2 j;let next:=NativePrinted.exponent (s/δ).log2 (j+1)
    let r:=rowGroup x y d;let c:=colGroup x y d;let e:=childE x y r c g;let n:=childV r c g;let pk:=packets (graphTag x y a)
    f (RawFamily.binarySource (by decide:8≤252) (dims E V H s δ j d.val g.val) (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:4≤252) (values e n pk next) (Scan.childBytes x y d g) ∧
    8*e<E ∧ (∀v,Fintype.card {i:Fin e//leftID x y r c g i=v}≤degree s δ) ∧
      (∀p,Fintype.card {i:Fin e//rightID x y r c g (placement (graphTag x y a)) i=p}≤degree s δ):=by
  obtain ⟨D,p,F,C,e,setup,writes⟩:=physical (by decide:8≤252) computed request sourceBudget lastRow
  obtain ⟨Q,q,J,A,b,child,step_⟩:=Scan.next_original
  obtain ⟨T,t,clock⟩:=NativeGraphProgram.composed setup child
  refine ⟨call D p Q,Preparation.slot p q,J∘F,T,t,clock,?_⟩
  intro E V H s δ j x y Y X d g pos large active dl dr
  let v:=dims E V H s δ j d.val g.val
  have fit:δ≤s:=by
    by_contra h;rw [Nat.div_eq_of_lt (by omega:s<δ)] at large;change 6≤0 at large;omega
  have src:=writes v (rawEdges x y Y X) ((Nat.zero_le _).trans_lt (enough v 3))
  have full:=src.trans (bytes v x y Y X pos fit)
  have req: F (RawFamily.binarySource (by decide) v (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:14≤252) (Scan.parentDims E V H (NativePrinted.exponent (s/δ).log2 j)
        d.val g.val (NativePrinted.exponent (s/δ).log2 (j+1))) (rawEdges x y Y X):=
    (Fields.word_bits _).symm.trans ((congrArg Fields.word full).trans (Fields.word_bits _))
  obtain ⟨out,size,dl',dr'⟩:=step_ E V H s δ j x y Y X d g pos large active dl dr
  exact ⟨(congrArg J req).trans out,size,dl',dr'⟩

end Paper7.NativeDfsSchedule
#print axioms Paper7.NativeDfsSchedule.scheduled
