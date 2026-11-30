import Paper7.WordMemoryPublicOutputRanges
import Paper7.WordMemoryPublicProcessorExecution
import Paper7.WordMemoryPublicOriginalPins
import Paper7.WordMemoryPublicPackingOriginal

/-! Emit the entire chronological response and original CPU-gate segments
from the computed archive. Each bit uses its actual numerical slot and
the CPU suffix conjunctions use the proven true execution checks. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open Arithmetic GateClauses MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open Bitonic.PublicAIG.Render (offset)

def replyFile (c : Processor s b B) (n : Term k):Source k:=
  loop n (echo (accumulator c index) (.constant B))
def stageFile (c : Processor s b B) (n : Term k):Source k:=
  loop n (echo (offset (startTerm c index) (stageOffset s b B)) (.constant (stage c).gates))
def replyBits (c : Processor s b B) (n : ℕ) (x : State s):=
  (List.ofFn (fun i:Fin n=>List.ofFn (bits (trueReplies c n x i)))).flatten

theorem emitted_replies (c : Processor s b B) (n : Term k) (v : Fin k → ℕ) (x : State s) (m : ℤ → Bool)
    (record:∀j<n.eval v,Present c x j m):result ((replyFile c n).chunks v) m=(m,replyBits c (n.eval v) x):=by
  let N:=n.eval v
  let f:=fun j=>List.ofFn (bits (answer c (actual c x j)))
  have run_ (j : ℕ) (fit:j<N):result ((echo (accumulator c index) (.constant B)).chunks (extend v j)) m=(m,f j):=by
    rw [echo_read]
    have A:(accumulator c index).eval (extend v j)=start c j+s+pinWidth b B:=by
      change (startTerm c index).eval (extend v j)+(s+pinWidth b B)=_
      rw [starts,index_value,←Nat.add_assoc]
    rw [A,(record j fit).reply]
  rw [replyFile,loop_reads n _ v m f run_,range_lists]
  have same:replies c (x,fun _=>0) N=trueReplies c N x:=List.ofFn_inj.mp
    ((replies_exact c (x,fun _=>0) N).trans (true_list c N x).symm)
  unfold replyBits;rw [←same];rfl

theorem emitted_stages (c : Processor s b B) (n : Term k) (v : Fin k → ℕ) (x : State s) (m : ℤ → Bool)
    (record:∀j<n.eval v,Present c x j m):
    result ((stageFile c n).chunks v) m=(m,stages c (x,fun _=>0) (n.eval v)):=by
  let f:=fun j=>GateClauses.values (stage c) (stageArgs c x j)
  have run_ (j : ℕ) (fit:j<n.eval v):
      result ((echo (offset (startTerm c index) (stageOffset s b B)) (.constant (stage c).gates)).chunks (extend v j)) m=(m,f j):=by
    rw [echo_read]
    have p:(offset (startTerm c index) (stageOffset s b B)).eval (extend v j)=start c j+stageOffset s b B:=by
      change (startTerm c index).eval (extend v j)+stageOffset s b B=_;rw [starts,index_value]
    rw [p];unfold f;rw [numbered_values]
    congr 2;funext i
    let a:Aux (stage c):=(numbered (stage c)).symm i
    have h:=(record j fit).gate a
    change m (start c j+stageOffset s b B+i.val:ℕ)=_
    simpa only [a,Equiv.apply_symm_apply] using h
  rw [stageFile,loop_reads n _ v m f run_,range_lists,stages_indexed];rfl

def report (c : Processor s b B) (n : Term k):Source k:=
  combine (replyFile c n) (combine (stageFile c n) (ones (offset n 1) (buffer c n)))

theorem full_report (c : Processor s b B) (n : Term k) (v : Fin k → ℕ) (x : State s) (m : ℤ → Bool)
    (record:∀j<n.eval v,Present c x j m):
    let N:=n.eval v
    let A:=result ((report c n).chunks v) m
    A.2=replyBits c N x++GateClauses.values (cpu c N) (traceInput x (trueReplies c N x)) ∧
      ∀i:ℕ,i<(buffer c n).eval v → A.1 i=m i:=by
  have same:replies c (x,fun _=>0) (n.eval v)=trueReplies c (n.eval v) x:=List.ofFn_inj.mp
    ((replies_exact c (x,fun _=>0) _).trans (true_list c _ x).symm)
  rw [report,combine,joined,emitted_replies c n v x m record]
  dsimp only
  rw [combine,joined,emitted_stages c n v x m record]
  dsimp only
  obtain ⟨truth,old⟩:=printed_ones (offset n 1) (buffer c n) v m
  have cpuVal:=cpu_aux c (x,fun _=>0) (n.eval v)
  rw [same] at cpuVal
  rw [cpuVal,truth]
  exact ⟨rfl,fun i h=>old i h.ne⟩

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.full_report
