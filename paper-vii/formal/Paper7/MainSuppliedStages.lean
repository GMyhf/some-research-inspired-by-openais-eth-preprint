import Paper7.MainSuppliedQuotient

/-! Independent coordinate layouts at successive or parallel blocks. The
scalar realization of every block is preserved and priced individually. -/
namespace Paper7.MainSupplied
open TreeDescent

inductive Stages (R : Type) : Type→Type→Type 1 where
  | supplied {I O : Type} (c : Circuit R I O) : Stages R I O
  | wire {I O : Type} (w : O→Wire R I) : Stages R I O
  | seq {I J O : Type} (p : Stages R I J) (q : Stages R J O) : Stages R I O
  | par {I J K : Type} (p : Stages R I J) (q : Stages R I K) : Stages R I (J⊕K)

def Stages.emit {R : Type} : {I O : Type} → Stages R I O → Circuit R I O
  | _,_,.supplied c => c
  | _,_,.wire w => .wiring w
  | _,_,.seq p q => .seq p.emit q.emit
  | _,_,.par p q => .par p.emit q.emit

def Stages.prices {R : Type} : {I O : Type} → Stages R I O → List ℕ
  | _,_,.supplied c => [c.gates]
  | _,_,.wire _ => []
  | _,_,.seq p q | _,_,.par p q => p.prices++q.prices

theorem Stages.total {R I O : Type} (p : Stages R I O) : p.emit.gates=p.prices.sum := by
  induction p <;> simp [Stages.emit,Stages.prices,Circuit.gates, *]

end Paper7.MainSupplied
#print axioms Paper7.MainSupplied.Stages.total
