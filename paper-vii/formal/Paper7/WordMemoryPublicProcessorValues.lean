import Paper7.WordMemoryPublicAuxiliaryOrder

/-! The exact original auxiliary order of the clocked processor on its
actual responses. The gate list consists of all chronological stage
segments and the final base and backward conjunctions. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open GateClauses

abbrev Frame (s b B : ℕ):=State s × Memory b B
def request (c : Processor s b B) (z : Frame s b B):=portAction c z.1
def answer (c : Processor s b B) (z : Frame s b B):=response z.2 (request c z)
def step_ (c : Processor s b B) (z : Frame s b B):Frame s b B:=
  (next c z.1 (answer c z),afterWrite z.2 (request c z))
def frame (c : Processor s b B) (z : Frame s b B):ℕ → Frame s b B
  | 0=>z | t+1=>frame c (step_ c z) t

theorem frame_next (c : Processor s b B) (z : Frame s b B) (t : ℕ):
    frame c z (t+1)=step_ c (frame c z t):=by
  induction t generalizing z with
  | zero=>rfl
  | succ t ih=>exact ih (step_ c z)

def replies (c : Processor s b B) (z : Frame s b B) (n : ℕ) (i : Fin n):=answer c (frame c z i.val)
theorem replies_exact (c : Processor s b B) (z : Frame s b B) (n : ℕ):
    List.ofFn (replies c z n)=(execute c z.1 z.2 n).replies:=by
  induction n generalizing z with
  | zero=>rfl
  | succ n ih=>
    rw [List.ofFn_succ]
    exact congrArg (answer c z :: ·) (ih (step_ c z))

theorem clean_answer (mem : Memory b B) (p : Option (Access b B)):
    checked p (response mem p)=true:=by
  cases p with
  | none=>rfl
  | some a=>cases w:a.write <;>simp [checked,response,isRead,w]

theorem clean_cpu (c : Processor s b B) (z : Frame s b B) (n : ℕ):
    cleanOf ((cpu c n).run (traceInput z.1 (replies c z n)))=true:=by
  have good:=cpu_correct c n z.1 (replies c z n)
  rw [good.2.2,replies_exact]
  let rs:=(execute c z.1 z.2 n).replies
  have len:rs.length=n:=replies_length .. 
  exact (Bool.and_eq_true_iff.mp ((predicted_unique c z.1 z.2 rs).mpr (by rw [len]))).1

def stages (c : Processor s b B) (z : Frame s b B):ℕ → List Bool
  | 0=>[] | n+1=>values (stage c) (stageInput z.1 (answer c z))++stages c (step_ c z) n

theorem cpu_aux (c : Processor s b B) (z : Frame s b B) (n : ℕ):
    values (cpu c n) (traceInput z.1 (replies c z n))=stages c z n++List.replicate (n+1) true:=by
  induction n generalizing z with
  | zero=>rfl
  | succ n ih=>
    let x:=traceInput z.1 (replies c z (n+1))
    let proc:=(stage c).run (stageInput z.1 (answer c z))
    let m:=Sum.elim x proc
    let arg:=traceInput (step_ c z).1 (replies c (step_ c z) n)
    let tail:=(cpu c n).run arg
    have route:x ∘ headPins s B n=stageInput z.1 (answer c z):=by funext i;cases i <;>rfl
    have sub:m ∘ tailPins s b B n=arg:=by funext i;cases i <;>rfl
    have proc_good:proc (.inr (.inr ()))=true:=(stage_spec c z.1 (answer c z)).2.2.trans (clean_answer ..)
    have tail_good:tail (.inr (.inr ()))=true:=clean_cpu c (step_ c z) n
    change values (cpu c (n+1)) x=_
    rw [cpu,values_thread,values_reindex,Block.run_reindex,route]
    change _ ++ values (((cpu c n).reindex (tailPins s b B n)).thread (collect s b B n)) m=_
    rw [values_thread,values_reindex,Block.run_reindex,sub]
    change _ ++ (values (cpu c n) arg ++ [proc (.inr (.inr ())) && tail (.inr (.inr ()))])=_
    rw [proc_good,tail_good,ih (step_ c z)]
    simp only [Bool.and_self,stages,List.append_assoc]
    rw [←List.replicate_succ']

theorem stages_indexed (c : Processor s b B) (z : Frame s b B) (n : ℕ):
    stages c z n=(List.ofFn (fun i:Fin n=>let u:=frame c z i.val
      values (stage c) (stageInput u.1 (answer c u)))).flatten:=by
  induction n generalizing z with
  | zero=>rfl
  | succ n ih=>rw [stages,List.ofFn_succ,List.flatten_cons,ih (step_ c z)];rfl

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.cpu_aux
