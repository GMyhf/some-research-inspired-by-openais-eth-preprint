import Paper7.WordMemoryPublicProcessorExecution
import Paper7.WordMultiTapeUniformFamily

/-! One finite ordinary machine for a fixed original processor. A single
unary clock and the original register bits suffice; it halts with the true
register output, every real response and the full original stage gate bank. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter

def CPU (c : Processor s b B):Family 1:=processor c (.var 0)
def Runs (F : Family 1) (c : Processor s b B):Prop:=
  ∃C d : ℕ,∀(n : ℕ) (m : ℤ → Bool),∃t,t ≤ C*(n+1)^d ∧
    let x:=wordAt (n:=s) m 0
    let end_:=run F.machine (F.boot (fun _=>n) m) t
    let out:=fun z=>end_.tape ((RecordSource.Physical.Producer.rear (1+F.recordPrinter.scratch)).slot 3) z 0
    wordAt out (start c n)=(execute c x (fun _=>0) n).finalState ∧
    (∀i:Fin n,wordAt out (start c i.val+s+pinWidth b B)=bits (trueReplies c n x i)) ∧
    (∀j<n,Present c x j out) ∧ F.machine.table.get (code (read end_))=none

theorem liftCPU (F : Family 1) (c : Processor s b B) (plan:∀n,F.rows (fun _=>n)=(CPU c).rows (fun _=>n)):Runs F c:=by
  obtain ⟨C,d,hw⟩:=F.physical
  refine ⟨C,d,?_⟩;intro n m
  obtain ⟨t,cost,mem,done⟩:=hw (fun _=>n) n (fun _=>le_rfl) m
  let M:=Interpreter.rows 0 m (F.rows (fun _=>n))
  let out:=fun z=>(run F.machine (F.boot (fun _=>n) m) t).tape ((RecordSource.Physical.Producer.rear (1+F.recordPrinter.scratch)).slot 3) z 0
  have equality:out=Interpreter.rows 0 m ((CPU c).rows (fun _=>n)):=by rw [←plan];exact funext mem
  obtain ⟨state_,replies_,record⟩:=end_to_end c (.var (0:Fin 1)) (fun _=>n) m
  refine ⟨t,cost,?_,?_,?_,done⟩
  · change wordAt out _=_;rw [equality];exact state_
  · intro i;change wordAt out _=_;rw [equality];exact replies_ i
  · intro j h;change Present c _ j out;rw [equality];exact record j h

theorem ordinaryCPU (c : Processor s b B):Runs (CPU c) c:=liftCPU (CPU c) c (fun _=>rfl)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.ordinaryCPU
