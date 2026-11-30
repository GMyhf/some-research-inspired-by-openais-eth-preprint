import Paper7.WordMemoryCachedAIGView

/-! One step of the actual cached AND builder, including cache hits,
constant folding, idempotence, opposite literals and insertion. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat
variable {α : Type} [DecidableEq α] [Hashable α]

theorem output_if (p:Prop) [Decidable p] (x y : AIG.Entrypoint α):output (if p then x else y)=if p then output x else output y:=by split <;>rfl

theorem ordered (G : AIG α) (a : AIG.BinaryInput G):
    output (AIG.mkGateCached.go G a)=(graph G).gateOrdered (pin a.lhs) (pin a.rhs):=by
  simp only [Graph.gateOrdered,constant_,←lookup]
  rcases G with ⟨ds,c,hd,pos,zero⟩
  rcases a with ⟨⟨i,bi,hi⟩,⟨j,bj,hj⟩⟩
  let G:AIG α:=⟨ds,c,hd,pos,zero⟩
  let l:G.Ref:=⟨i,bi,hi⟩;let r:G.Ref:=⟨j,bj,hj⟩
  let d:AIG.Decl α:=.gate (.mk i bi) (.mk j bj)
  cases H:c.get? d with
  | some hit=>
    have yes:c.get? (.gate (.mk i bi) (.mk j bj))=some hit:=H
    simp only [AIG.mkGateCached.go,pin,decl,yes,Option.map_some];rfl
  | none=>
    have no:c.get? (.gate (.mk i bi) (.mk j bj))=none:=H
    simp only [AIG.mkGateCached.go,pin,decl,no,Option.map_none]
    cases L:G.getConstant l with
    | some lb=>cases R:G.getConstant r with
      | some rb=>cases lb <;>cases rb <;>rfl
      | none=>cases lb <;>rfl
    | none=>cases R:G.getConstant r with
      | some rb=>cases rb <;>rfl
      | none=>
        simp only [output_if,beq_iff_eq]
        by_cases id_:i=j
        · by_cases same:bi=bj
          · simp only [id_,same,if_true];rfl
          · simp only [if_pos id_,if_neg same];rfl
        · simp only [if_neg id_]
          exact Prod.ext (push_view ..) rfl

theorem and_gate (G : AIG α) (a : AIG.BinaryInput G):
    output (G.mkGateCached a)=(graph G).andGate (pin a.lhs) (pin a.rhs):=by
  rw [AIG.mkGateCached,Graph.andGate];change _=(if a.lhs.gate<a.rhs.gate then _ else _)
  split <;>exact ordered .. 

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.and_gate
