import Paper7.WordMemoryBoundedRelation

/-! Expose every actual gate of the bounded-arity verifier, including
unused AIG declarations and every compare/exchange payload bit.
The monitored circuit shares the original gates exactly. -/
namespace Paper7.WordSimulation.GateClauses
open Std.Sat

def exposed : {I O : Type}→(c : Block I O)→Block I (O⊕Aux c)
  | _,_,.wire f=>.wire (Sum.elim f Empty.elim)
  | _,_,.constant b=>(Block.constant b).project (fun _=>())
  | _,_,.binary op i j=>(Block.binary op i j).project (fun _=>())
  | _,_,.seq a b=>
      .seq (exposed a) (((exposed b).reindex Sum.inl).thread (.wire (fun z=>match z with
        | .inl o=>.inr (.inl o) | .inr (.inl i)=>.inl (.inr i) | .inr (.inr j)=>.inr (.inr j))))
  | _,_,.fork a b=>
      (Block.fork (exposed a) (exposed b)).project (fun z=>match z with
        | .inl (.inl x)=>.inl (.inl x) | .inl (.inr y)=>.inr (.inl y)
        | .inr (.inl x)=>.inl (.inr x) | .inr (.inr y)=>.inr (.inr y))
  | _,_,.aig G input out=>.aig G input (Sum.elim out (fun i=>⟨i.val,false,i.isLt⟩))

theorem exposed_value {I O : Type} (c : Block I O) (v : I→Bool) :
    (exposed c).run v=Sum.elim (c.run v) (gateValues c v):=by
  induction c with
  | wire f=>funext z;cases z with | inl=>rfl | inr e=>exact e.elim
  | constant b=>funext z;cases z <;> rfl
  | binary op i j=>funext z;cases z <;> rfl
  | seq a b ha hb=>
    funext z
    simp only [exposed,Block.run,Block.run_thread,Block.run_reindex,ha,hb,Function.comp_def,Sum.elim_inl]
    rcases z with o|(i|j) <;> rfl
  | fork a b ha hb=>
    funext z
    rcases z with (i|j)|(u|p) <;> simp [exposed,Block.run_project,Block.run,gateValues,ha,hb]
  | @aig I O n G f out=>
    funext z;cases z with
    | inl o=>rfl
    | inr j=>change (aigValue G (v ∘ f) j ^^ false)=_;exact Bool.xor_false _

theorem exposed_cost {I O : Type} (c : Block I O) : (exposed c).gates=c.gates:=by
  induction c with
  | wire=>rfl
  | constant=>rfl
  | binary=>rfl
  | seq a b ha hb=>simp [exposed,Block.gates,Block.gates_thread,ha,hb]
  | fork a b ha hb=>simp [exposed,Block.gates,ha,hb]
  | aig=>rfl

end Paper7.WordSimulation.GateClauses
#print axioms Paper7.WordSimulation.GateClauses.exposed_value
#print axioms Paper7.WordSimulation.GateClauses.exposed_cost
