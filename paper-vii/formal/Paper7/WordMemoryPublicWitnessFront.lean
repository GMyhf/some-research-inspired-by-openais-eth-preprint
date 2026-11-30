import Paper7.WordMemoryPublicProcessorStream
import Paper7.WordMemoryPublicPackingOriginal

/-! The first part of the full witness machine emits the actual external
bits, computes the real clock trace, and emits the entire response and
CPU-auxiliary prefix while retaining the original archive. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
open Arithmetic GateClauses MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open ProcessorTrace

def clock1:Term 1:=.var 0
def front (c : Processor s b B):Source 1:=
  combine (echo (.constant 0) (.constant s))
    (combine (only (processor c clock1)) (report c clock1))

theorem front_done (c : Processor s b B) (n : ℕ) (m : ℤ → Bool):
    let v:Fin 1 → ℕ:=fun _=>n
    let x:=wordAt (n:=s) m 0
    let A:=result ((front c).chunks v) m
    A.2=List.ofFn x++(replyBits c n x++GateClauses.values (cpu c n) (traceInput x (trueReplies c n x))) ∧
      (∀j<n,Present c x j A.1) ∧ wordAt A.1 (start c n)=(execute c x (fun _=>0) n).finalState:=by
  let v:Fin 1 → ℕ:=fun _=>n
  let x:=wordAt (n:=s) m 0
  let M:=rows 0 m ((processor c clock1).rows v)
  let P:=result ((report c clock1).chunks v) M
  have first_:result ((echo (.constant 0) (.constant s)).chunks v) m=(m,List.ofFn x):=echo_read .. 
  have routed:result ((only (processor c clock1)).chunks v) m=(M,[]):=rfl
  obtain ⟨final_,_,archive⟩:=end_to_end c clock1 v m
  obtain ⟨bits_,kept⟩:=full_report c clock1 v x M archive
  have limit:(buffer c clock1).eval v=start c (n+1)+s:=Packing.buffer_value ..
  have cur:start c n ≤ start c (n+1):=start_mono c (Nat.le_succ _)
  change ∀i:ℕ,i<(buffer c clock1).eval v → P.1 i=M i at kept
  have result_:result ((front c).chunks v) m=(P.1,List.ofFn x++P.2):=by
    change result (((echo (.constant 0) (.constant s)).chunks v)++((only (processor c clock1)).chunks v++(report c clock1).chunks v)) m=_
    rw [joined,first_];dsimp only;rw [joined,routed];rfl
  dsimp only
  rw [result_]
  refine ⟨congrArg (List.ofFn x++·) bits_,?_,?_⟩
  · intro j small;apply present_kept c x j M P.1 _ (archive j small)
    have room:=earlier c small
    exact fun i h=>kept i (by rw [limit];omega)
  · funext i
    exact (kept _ (by rw [limit];have:=i.isLt;omega)).trans (congrFun final_ i)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Witness.front_done
