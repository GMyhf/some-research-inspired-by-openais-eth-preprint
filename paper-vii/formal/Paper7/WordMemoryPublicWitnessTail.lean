import Paper7.WordMemoryPublicWitnessPacked
import Paper7.WordMemoryPublicAdjacentStream

/-! The same machine sorts the generated word bank, emits all original
comparison and adjacent-check gates, and then reads the original processor
output registers from the protected low prefix. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
open Arithmetic Bitonic GateClauses MultiTape MultiTape.CounterCode.Stmt.Emitter
open ProcessorTrace (Present wordAt)

def sorting (c : Processor s b B):Source 3:=Events.inBank clock (wordWidth b B) (bank c) (scratch c)
def checking (c : Processor s b B):Source 3:=Adjacent.checksAnd b B layers capacity (bank c) (scratch c)
def finalRegisters (c : Processor s b B):Source 3:=echo (ProcessorTrace.startTerm c clock) (.constant s)
def afterPacking (c : Processor s b B):Source 3:=combine (sorting c) (combine (checking c) (finalRegisters c))

theorem after_packing (c : Processor s b B) (n : ℕ) (x : State s) (m : ℤ → Bool)
    (input:Events.Stored (wordW b B n) (wordStart c n) (slots (depth n)) m (wordInput c x n))
    (registers:wordAt m (ProcessorTrace.start c n)=(execute c x (fun _=>0) n).finalState):
    let v:=geometry n
    let R:=result ((afterPacking c).chunks v) m
    R.2=GateClauses.values ((sort (depth n)).block (wordW b B n)) (stimulus (depth n) (wordW b B n) (wordInput c x n))++
       ((GateClauses.values (checkBlock b B n) (sortedBits c x n)++[true])++
         List.ofFn (execute c x (fun _=>0) n).finalState):=by
  let v:=geometry n
  let Q:=result ((sorting c).chunks v) m
  let A:=result ((checking c).chunks v) Q.1
  have geo:wordStart c n+slots (depth n)*wordW b B n ≤ (scratch c).eval v:=(space c n).symm.le
  obtain ⟨comparisons,stored,oldQ⟩:=Events.bank_sorted clock (wordWidth b B) (bank c) (scratch c) v (wordInput c x n) m geo input
  obtain ⟨checks,oldA⟩:=Adjacent.checked b B layers capacity (bank c) (scratch c) v Q.1 rfl
    (sortedInput c x n) geo stored (final_accepts c x n)
  have cur:ProcessorTrace.start c n≤ProcessorTrace.start c (n+1):=ProcessorTrace.start_mono c (Nat.le_succ n)
  have low:=cut_inside c n
  rw [limit] at low
  have state_:wordAt A.1 (ProcessorTrace.start c n)=(execute c x (fun _=>0) n).finalState:=by
    rw [←registers];funext i
    have ib:ProcessorTrace.start c n+i.val<wordStart c n:=by have:=i.isLt;omega
    have it:ProcessorTrace.start c n+i.val<(scratch c).eval v:=by omega
    exact (oldA _ it).trans (oldQ _ ib)
  have end_:result ((finalRegisters c).chunks v) A.1=(A.1,List.ofFn (execute c x (fun _=>0) n).finalState):=by
    rw [finalRegisters,echo_read,ProcessorTrace.starts]
    change (A.1,List.ofFn (wordAt A.1 (ProcessorTrace.start c n)))=_
    rw [state_]
  change (result ((sorting c).chunks v++((checking c).chunks v++(finalRegisters c).chunks v)) m).2=_
  rw [joined]
  change Q.2++(result ((checking c).chunks v++(finalRegisters c).chunks v) Q.1).2=_
  rw [joined];change Q.2++(A.2++(result ((finalRegisters c).chunks v) A.1).2)=_
  rw [end_];exact congrArg₂ List.append comparisons (congrArg (·++_) checks)

def tail (c : Processor s b B):Source 3:=combine (packed c) (afterPacking c)

theorem tail_done (c : Processor s b B) (n : ℕ) (x : State s) (m : ℤ → Bool)
    (archive:∀j<n,Present c x j m) (regs:wordAt m (ProcessorTrace.start c n)=(execute c x (fun _=>0) n).finalState):
    let d:=depth n
    let A:=result ((tail c).chunks (geometry n)) m
    A.2=GateClauses.values (inputBlock b B n d) (originalPins c x n)++
      (GateClauses.values ((sort d).block (wordW b B n)) (stimulus d (wordW b B n) (wordInput c x n))++
       ((GateClauses.values (checkBlock b B n) (sortedBits c x n)++[true])++
        List.ofFn (execute c x (fun _=>0) n).finalState)):=by
  let v:=geometry n;let P:=result ((packed c).chunks v) m
  obtain ⟨bits_,stored,old⟩:=packed_done c n x m archive
  have reg:wordAt P.1 (ProcessorTrace.start c n)=(execute c x (fun _=>0) n).finalState:=by
    rw [←regs];funext i
    apply old
    rw [limit]
    exact Nat.add_lt_add_of_le_of_lt (ProcessorTrace.start_mono c (show n≤n+1 from Nat.le_succ n)) i.isLt
  rw [tail,combine,joined]
  exact congrArg₂ List.append bits_ (after_packing c n x P.1 stored reg)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness.tail_done
