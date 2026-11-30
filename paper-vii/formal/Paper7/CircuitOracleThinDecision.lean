import Paper7.CircuitOracleThinRequest
import Paper7.CircuitOraclePhysicalCall

/-! One fixed deterministic oracle machine for each original clocked
nondeterministic machine and fixed payload tag. The supplied width
program is ordinary and the genuine oracle is used only by the final
submission after the entire canonical address has been written. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
open Preparation SquareMachine ReductionLanguages

def machine (H : WidthMachine.Computes w) (m : Payload.Program) (d : Option ℕ) :=
  let h:=SquareMachine.lead m d
  Handoff.call (ThinInput.pair H h.length) (ThinInput.out H) (code h m.2.2.2).ask

def total (H : WidthMachine.Computes w) (c k n : ℕ) :=
  ThinInput.fileTime H c n+1+(charge c k n (ThinInput.value w c n)+3)

theorem verdict (H : WidthMachine.Computes w) (m : Payload.Program) (d : Option ℕ) (x : Input) (r : Raw→Bool) :
    let A:=(Payload.scheme (Stage.Thin.growth w)).oracle r
    let M:=machine H m d
    ∃t≤total H (SquareMachine.lead m d).length m.2.2.2 x.1,
      let C:=M.execute A 0 (M.initial x) t
      M.command C=.halt ∧ M.readout C=Payload.select d
        (m.2.2.1.count A 0 (m.2.2.1.main.initial x) (Payload.clock m x.1)) := by
  let A:=(Payload.scheme (Stage.Thin.growth w)).oracle r
  let h:=SquareMachine.lead m d
  obtain ⟨t,le,done,head,word⟩:=ThinInput.packed H h.length x
  obtain ⟨u,lu,stop,asked⟩:=query w m d x A
  obtain ⟨v,lv,halted,same⟩:=Handoff.called (ThinInput.pair H h.length) (ThinInput.out H) (code h m.2.2.2).ask A x
    (WidthMachine.media (ThinInput.value w h.length) x) t u done head word stop
  refine ⟨v,by dsimp only [h] at *;unfold total;omega,halted,same.trans (asked.trans ?_)⟩
  have raw : Fields.word (sourceWord x)=x := Fields.word_bits x
  simpa only [raw,show (sourceWord x).length=x.1 by simp [sourceWord]] using
    Payload.original (Stage.Thin.growth w) r m d (sourceWord x)

theorem decision (H : WidthMachine.Computes w) (m : Payload.Program) (r : Raw→Bool) :
    let A:=(Payload.scheme (Stage.Thin.growth w)).oracle r
    DecidesWithin (machine H m none) A (fun x=>0<m.2.2.1.count A 0 (m.2.2.1.main.initial x) (Payload.clock m x.1))
      (total H (SquareMachine.lead m none).length m.2.2.2) := by
  dsimp only
  intro x
  obtain ⟨t,le,stop,ok⟩:=verdict H m none x r
  exact ⟨t,le,stop,by rw [ok];simp [Payload.select,Nat.pos_iff_ne_zero]⟩

end Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinQuery.decision
