import Paper7.WordMemoryPublicProcessorStream
import Paper7.WordMemoryPublicAdjacentOrder

/-! Decompose the single original witness circuit on its true responses.
The processor, input packing, actual sorting and actual adjacent checks
retain their original successive auxiliary number intervals. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open Arithmetic Bitonic GateClauses
open ProcessorTrace (postedPins)

def originalPins (c : Processor s b B) (x : State s) (n : ℕ) (z : Fin n × SourcePin b B):=
  postedPins c x z.1.val z.2
def wordInput (c : Processor s b B) (x : State s) (n : ℕ):=sourceRows (depth n) (actions (originalPins c x n))
def sortedInput (c : Processor s b B) (x : State s) (n : ℕ):=(sort (depth n)).run (wordInput c x n)
def wordW (b B n : ℕ):=PackedLog.width b B (depth n)
def checkBlock (b B n : ℕ):=checks none (pins b B (depth n) (depth n))
def sourceInput (c : Processor s b B) (x : State s) (n : ℕ):=traceInput x (trueReplies c n x)
def sortedBits (c : Processor s b B) (x : State s) (n : ℕ):=
  stimulus (depth n) (wordW b B n) (sortedInput c x n)

theorem final_accepts (c : Processor s b B) (x : State s) (n : ℕ):
    (checkBlock b B n).run (sortedBits c x n) ()=true:=by
  let X:=sourceInput c x n
  let N:=cpu c n
  let y:=N.run X
  have yes:=((witnessCircuit_correct c n x (trueReplies c n x)).1).mpr (true_list c n x)
  change (cleanOf y && (sourceBlock b B n).run (fun z=>y (.inr (.inl z))) ())=true at yes
  have accepted_:=Bool.and_eq_true_iff.mp yes |>.2
  have pins_:(fun z=>y (.inr (.inl z)))=originalPins c x n:=ProcessorTrace.pins_of_original ..
  rw [pins_] at accepted_
  change (checkBlock b B n).run (((sort (depth n)).block (wordW b B n)).run
    ((inputBlock b B n (depth n)).run (originalPins c x n))) ()=true at accepted_
  have source:(inputBlock b B n (depth n)).run (originalPins c x n)=
      stimulus (depth n) (wordW b B n) (wordInput c x n):=inputBlock_correct _
  have gate:((sort (depth n)).block (wordW b B n)).run (stimulus (depth n) (wordW b B n) (wordInput c x n))=
      sortedBits c x n:=Net.block_correct ..
  rw [source,gate] at accepted_
  exact accepted_

theorem true_gates (c : Processor s b B) (x : State s) (n : ℕ):
    let d:=depth n
    let X:=sourceInput c x n
    let input:=originalPins c x n
    GateClauses.values (witnessCircuit c n) X=GateClauses.values (cpu c n) X++
      (GateClauses.values (inputBlock b B n d) input++
        (GateClauses.values ((sort d).block (wordW b B n)) (stimulus d (wordW b B n) (wordInput c x n))++
         (GateClauses.values (checkBlock b B n) (sortedBits c x n)++[true]))):=by
  let X:=sourceInput c x n
  let N:=cpu c n;let y:=N.run X
  let V:=sourceBlock b B n
  have pins_:(fun z=>y (.inr (.inl z)))=originalPins c x n:=ProcessorTrace.pins_of_original ..
  have accepted_:=((witnessCircuit_correct c n x (trueReplies c n x)).1).mpr (true_list c n x)
  change (cleanOf y && V.run (fun z=>y (.inr (.inl z))) ())=true at accepted_
  have shape:GateClauses.values (witnessCircuit c n) X=
      GateClauses.values N X++(GateClauses.values V (fun z=>y (.inr (.inl z)))++[cleanOf y && V.run (fun z=>y (.inr (.inl z))) ()]):=by
    simp only [witnessCircuit,GateClauses.values,values_thread,values_reindex,values_project,List.nil_append]
    rfl
  dsimp only
  rw [shape,accepted_,pins_]
  change _++((GateClauses.values (inputBlock b B n _) _++(GateClauses.values ((sort _).block _) _++
    GateClauses.values (checkBlock b B n) _))++[true])=_
  rw [inputBlock_correct,Net.block_correct]
  simp only [List.append_assoc]
  rfl

end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.final_accepts
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.true_gates
