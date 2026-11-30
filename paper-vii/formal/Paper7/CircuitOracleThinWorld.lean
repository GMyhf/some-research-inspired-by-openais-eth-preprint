import Paper7.CircuitOracleThinCountUniform

/-! All upper and lower conclusions refer to the identical completed
oracle. A machine and its clock are chosen before the exponent in
each of the decision and full counting assertions. -/
namespace Paper7.CircuitLanguages.Relativized.Stage.Thin
open Counter ReductionLanguages Filter Asymptotics Gates

def SmallClock (T : ℕ→ℕ) := ∀ε : ℝ,0<ε→∀ᶠn : ℕ in atTop,(T n:ℝ)≤(2:ℝ)^((n:ℝ)^ε)
def Decided (H : WidthMachine.Computes w) (A : Word→Bool) (m : Payload.Program) := let T:=ThinQuery.total H (SquareMachine.lead m none).length m.2.2.2
  Relativized.DecidesWithin (ThinQuery.machine H m none) A (fun x=>0<m.2.2.1.count A 0 (m.2.2.1.main.initial x) (Payload.clock m x.1)) T ∧ SmallClock T
def Counted (H : WidthMachine.Computes w) (A : Word→Bool) (m : Payload.Program) :=
  (∀x : Input,let T:=Payload.clock m x.1
    let v:=m.2.2.1.count A 0 (m.2.2.1.main.initial x) T
    let M:=ThinCount.counter H m
    ∃t≤ThinCount.total H m x.1,let C:=M.execute A 0 (M.initial x) t
      M.command C=.halt ∧ C.head (ThinCount.binaryPort H m)=T+1 ∧
      (∀z b,C.tape (ThinCount.binaryPort H m) z b=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field (T+1) v)) z b) ∧
      CircuitEncoding.Code.readNumber (T+1) (List.ofFn (fun i : Fin (T+1)=>C.tape (ThinCount.binaryPort H m) (i.val:ℤ) 0))=some (v,[])) ∧ SmallClock (ThinCount.total H m)

def Hard (w : ℕ→ℕ) (A : Word→Bool) :=
  ∀(q k : ℕ) (M : Relativized.Machine q k) (a c : ℕ) (r : ℕ→ℝ),r =o[atTop] (fun j : ℕ=>(j:ℝ)) →
    ¬∀ᶠn in atTop,∀x : Fin n→Bool,(GatePrinter.output w ⟨n,x⟩).1≤16*(n+2)*(1+(n+3).log2) →
      (∀y z,(one (List.ofFn x) (w n)).value A y=true → (one (List.ofFn x) (w n)).value A z=true → y=z) →
        Gates.Lower.proposed M A w a c r ⟨n,x⟩

theorem full (h : Hypotheses w) (H : WidthMachine.Computes w) :
    ∃R : Regime (Payload.scheme (growth w)),R.w=w ∧ (∀n,R.T n=2^(w n/4)) ∧
      let A:=(Payload.scheme (growth w)).oracle R.full
      (∀m : Payload.Program,Decided H A m ∧ Counted H A m) ∧ Hard w A := by
  obtain ⟨R,width,clock,excluded⟩:=Gates.Lower.thin_files h H
  refine ⟨R,width,clock,?_,excluded⟩
  intro m
  obtain ⟨dec,dc⟩:=ThinQuery.uniform h H m
  obtain ⟨counted,cc⟩:=ThinCount.uniform h H m
  exact ⟨⟨dec R.full,dc⟩,counted R.full,cc⟩
end Paper7.CircuitLanguages.Relativized.Stage.Thin
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.full
