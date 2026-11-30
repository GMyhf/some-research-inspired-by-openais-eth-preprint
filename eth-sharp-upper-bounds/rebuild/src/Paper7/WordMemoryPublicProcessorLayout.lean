import Paper7.WordMemoryPublicProcessorValues
import Paper7.WordMemoryPublicProcessorScan
import Paper7.NativeBinaryCopy

/-! Physical layout for a chronological clock. The next register bank is
the last consecutive output of the preceding real stage. An older request
is addressed by its clock index and its bounded-width field code. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open MultiTape.CounterCode.Stmt.Emitter.Public
open Bitonic.PublicAIG.Render (offset)

def stageOffset (s b B : ℕ):=s+pinWidth b B+B
def postedOffset (c : Processor s b B):=stageOffset s b B+(stage c).gates
def stride (c : Processor s b B):=postedOffset c+pinWidth b B
def start (c : Processor s b B) (j : ℕ):=j*stride c
def startTerm (c : Processor s b B) (j : Term k):=j.times (.constant (stride c))
theorem starts (c : Processor s b B) (j : Term k) (v : Fin k → ℕ):
    (startTerm c j).eval v=start c (j.eval v):=by rw [startTerm,Term.times_value];rfl

def takeStep {s b B : ℕ} (j : Fin (pinWidth b B+s)):StepOut s b B:=
  if h:j.val<pinWidth b B then .inr (.inl (pinAt ⟨j.val,h⟩))
  else .inl ⟨j.val-pinWidth b B,by have:=j.isLt;omega⟩

theorem take_register (i : Fin s):
    takeStep (b:=b) (B:=B) ⟨pinWidth b B+i.val,by have:=i.isLt;omega⟩=.inl i:=by
  simp [takeStep]
theorem take_pin (p : SourcePin b B):
    takeStep (s:=s) ⟨(pinNo p).val,by have:=(pinNo p).isLt;omega⟩=.inr (.inl p):=by
  simp [takeStep,(pinNo p).isLt,pin_at]

def rawIssue (c : Processor s b B) (base scratch : Term k):Family k:=
  Static.update c.issue (pinWidth b B) pinAt (vector base) scratch (offset base s)
def stageRows (c : Processor s b B) (base : Term k):Family k:=
  let inputs:Fin s ⊕ Fin B → Static.Wire k:=
    Sum.elim (vector base) (vector (offset base (s+pinWidth b B)))
  (Static.compile (Static.store (stage c) (pinWidth b B+s) takeStep) inputs
    (offset base (stageOffset s b B))).code

def accumulator (c : Processor s b B) (j : Term k):=offset (startTerm c j) (s+pinWidth b B)
def historyLoop (c : Processor s b B) (t tmp : Term k):Family k:=
  .each t (scanCell b B (offset (startTerm c t.up) s) (offset (startTerm c index) s)
    (accumulator c t.up) tmp.up)
def advance (c : Processor s b B) (t tmp : Term k):Family k:=
  let A:=startTerm c t
  let read:=accumulator c t
  .seq (rawIssue c A tmp) <| .seq (NativeBinary.zeroTemplate (.constant B) read) <|
    .seq (historyLoop c t tmp) <| .seq (finishRead b B (offset A s) read tmp) (stageRows c A)

theorem written_raw (c : Processor s b B) (base tmp : Term k) (v : Fin k → ℕ)
    (space:base.eval v+s+pinWidth b B ≤ tmp.eval v) (m : ℤ → Bool):
    let out:=rows 0 m ((rawIssue c base tmp).rows v)
    (∀p:SourcePin b B,out (base.eval v+s+(pinNo p).val:ℕ)=c.issue.run (fun i=>m (base.eval v+i.val:ℕ)) p) ∧
      ∀i:ℕ,i<base.eval v+s → out i=m i:=by
  let a:=base.eval v
  have exact_:=Static.changed c.issue (pinWidth b B) pinAt (vector base) tmp (offset base s) v
    (by intro i;change a+i.val<tmp.eval v;have:=i.isLt;change a+s+pinWidth b B ≤ tmp.eval v at space;omega)
    space m
  refine ⟨?_,fun i h=>exact_.2 i (by omega) (Or.inl h)⟩
  intro p
  have h:=exact_.1 (pinNo p)
  rw [pin_at] at h
  simpa only [vector,direct,Static.Wire.at_,sample,Bool.xor_false] using h

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.ProcessorTrace.written_raw
