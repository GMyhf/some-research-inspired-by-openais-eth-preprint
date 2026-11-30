import Paper7.WordMemoryForwardTrace
import Paper7.WordMemoryGateWitness

/-! Generate the unique full satisfying extension of the same sorted
memory relation from only the original register bits. All processor,
sorting, exchange and adjacent-check gate bits appear as outputs. -/
namespace Paper7.WordSimulation.PackedLog.Reply
open Arithmetic GateClauses DefinitionalCNF

def candidate : TraceIn s B n→Fin s ⊕ Observed s B n:=Sum.elim Sum.inl (fun z=>.inr (.inr z))

def field (c : Processor s b B) (n : ℕ) :
    Var c n→(Fin s⊕Observed s B n) ⊕ ((Fin s⊕Unit)⊕Aux (witnessCircuit c n))
  | .inl (.inl i)=>.inl (candidate i)
  | .inl (.inr i)=>.inr (.inr i)
  | .inr i=>.inr (.inl (.inl i))

def full (c : Processor s b B) (n : ℕ) : Block (Fin s) (Var c n):=
  (compute c n).thread (((exposed (witnessCircuit c n)).reindex candidate).thread (.wire (field c n)))

theorem full_value (c : Processor s b B) (n : ℕ) (v : State s) :
    let r:=trueReplies c n v
    (full c n).run v=binding c n v r (gateValues (witnessCircuit c n) (traceInput v r)) (execute c v (fun _=>0) n).finalState:=by
  let r:=trueReplies c n v
  let W:=witnessCircuit c n
  let src:=traceInput v r
  let A:=Sum.elim v (result c v (fun _=>0) n)
  have q : A ∘ candidate=src:=by funext i;cases i <;> rfl
  have ok:=witnessCircuit_correct c n v r
  have accepted_ : W.run src (.inr ())=true:=ok.1.mpr (true_list c n v)
  have state_ :=ok.2 accepted_
  have data : (full c n).run v=(Sum.elim A (Sum.elim (W.run src) (gateValues W src))) ∘ (field c n):=by
    simp only [full,Block.run_thread,Block.run_reindex,compute_value,show Sum.elim v (result c v (fun _=>0) n)=A from rfl,
      q,exposed_value,Block.run,W]
  rw [data]
  funext i
  rcases i with (z|g)|o
  · exact congrFun q z
  · rfl
  · exact congrFun state_ o

theorem full_holds (c : Processor s b B) (n : ℕ) (v : State s) : Holds (relation c n) ((full c n).run v):=by
  rw [full_value];exact (relation_iff ..).mpr ⟨rfl,rfl,rfl⟩

theorem full_cost (c : Processor s b B) (n : ℕ) :
    (full c n).gates≤n*coefficient c n+(witnessCircuit c n).gates:=by
  simpa only [full,Block.gates_thread,Block.gates_reindex,Block.gates,Nat.add_zero,exposed_cost] using
    Nat.add_le_add_right (compute_cost c n) (witnessCircuit c n).gates

end Paper7.WordSimulation.PackedLog.Reply
#print axioms Paper7.WordSimulation.PackedLog.Reply.full_holds
#print axioms Paper7.WordSimulation.PackedLog.Reply.full_cost
