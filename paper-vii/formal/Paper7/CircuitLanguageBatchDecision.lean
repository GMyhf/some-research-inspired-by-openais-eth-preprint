import Paper7.CircuitLanguageBatchFold

/-! A fixed ordinary machine evaluates an arbitrary length list of
weak-solver questions, reusing its actual finite control and clearing
each two-sided scratch region. The conjunction cost contains the
actual time of every solver invocation and all word preparation. -/
namespace Paper7.CircuitLanguages.Preparation.Batch
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

def driver (D : Decider) := Scratch.Map.device (DecisionOutput.device D) (DecisionOutput.destination D)
def out (D : Decider) : Fin (driver D).k := Scratch.Map.output (DecisionOutput.device D) (DecisionOutput.destination D)
def scanner:=call (warm (.ofCode code)) (port 1) Decoder.Optional.bitMachine
def machine (D : Decider) := call (driver D) (out D) scanner

def fee (xs : List Word) (T : ℕ→ℕ) :=
  (xs.map (fun q=>Scratch.Map.charge q.length (T q.length+3) 1)).sum+3*xs.length+2+1+(3*xs.length+6+1+1)

theorem all_bits (ys : List Bool) :
    let x:=Fields.word (encoded ys)
    ∃t≤3*ys.length+6+1+1,let C:=run scanner.machine (scanner.initial x) t
      scanner.stopped C ∧ C.register scanner.accept=ys.all id := by
  let x:=Fields.word (encoded ys)
  obtain ⟨t,lt,ok,head,file⟩:=fold ys
  obtain ⟨stop,value⟩:=Decoder.Optional.bit_run (Fields.word [ys.all id])
  obtain ⟨u,lu,done,answer⟩:=called (warm (.ofCode code)) (port 1) Decoder.Optional.bitMachine x [ys.all id] t 1 ok head file stop
  have bit : Decoder.Optional.status (Fields.word [ys.all id])=ys.all id:=by exact (Tagged.at_first [] [] (ys.all id)).1
  exact ⟨u,by omega,done,answer.trans (value.trans bit)⟩

theorem execute (D : Decider) (T : ℕ→ℕ) (answers : Word→Bool) (xs : List Word)
    (correct : ∀q∈xs,∃u≤T q.length,let C:=run D.machine (D.initial (Fields.word q)) u
      D.stopped C ∧ C.register D.accept=answers q) :
    let x:=Fields.word (Scratch.Map.records xs)
    ∃t≤fee xs T,let C:=run (machine D).machine ((machine D).initial x) t
      (machine D).stopped C ∧ C.register (machine D).accept=xs.all answers := by
  let ys:=xs.map answers
  let x:=Fields.word (Scratch.Map.records xs)
  have valid (q : Word) (mem : q∈xs) : Scratch.Map.Valid (DecisionOutput.device D) (DecisionOutput.destination D)
      id (fun z=>[answers z]) (fun z=>T z.length+3) q := by
    obtain ⟨u,le,stop,answer⟩:=correct q mem
    obtain ⟨v,lv,done,head,file⟩:=DecisionOutput.printed D (Fields.word q) u stop
    rw [answer] at file
    exact ⟨v,lv.trans (Nat.add_le_add_right le 3),done,head,file⟩
  obtain ⟨v,lv,done,origin,bytes⟩:=Scratch.Map.executes (DecisionOutput.device D) (DecisionOutput.destination D)
    xs id (fun z=>[answers z]) (fun z=>T z.length+3) valid
  have raw : Scratch.Map.media id xs=Scratch.Map.records xs:=by simp [Scratch.Map.media]
  have result : Scratch.Map.media (fun z=>[answers z]) xs=encoded ys:=by simp only [encoded,Scratch.Map.media,ys,List.map_map,Function.comp_def]
  rw [raw] at bytes done origin
  rw [result] at bytes
  rw [result,length,show ys.length=xs.length from List.length_map answers] at lv
  obtain ⟨u,lu,halt,ok⟩:=all_bits ys
  obtain ⟨t,lt,ended,answer⟩:=called (driver D) (out D) scanner x (encoded ys) v u done origin bytes halt
  have le : v≤(xs.map (fun q=>Scratch.Map.charge q.length (T q.length+3) 1)).sum+3*xs.length+2:=lv
  have small : u≤3*xs.length+6+1+1:=by simpa only [ys,List.length_map] using lu
  have total : t≤fee xs T:=lt.trans (Nat.add_le_add (Nat.add_le_add_right le 1) small)
  exact ⟨t,total,ended,answer.trans (ok.trans (by simp [ys]))⟩

theorem from_decider (D : Decider) (T : ℕ→ℕ) (K : Language) (h : ReductionLanguages.DecidesWithin D K T) (xs : List Word) :
    let x:=Fields.word (Scratch.Map.records xs)
    ∃t≤fee xs T,let C:=run (machine D).machine ((machine D).initial x) t
      (machine D).stopped C ∧ (C.register (machine D).accept=true ↔ ∀q∈xs,K (Fields.word q)) := by
  classical
  let b:=fun q=>decide (K (Fields.word q))
  have owns (q : Word) (_ : q∈xs) : ∃u≤T q.length,let C:=run D.machine (D.initial (Fields.word q)) u
      D.stopped C ∧ C.register D.accept=b q := by
    obtain ⟨u,le,ok,test⟩:=h (Fields.word q)
    exact ⟨u,le,ok,Bool.eq_iff_iff.mpr (by simpa [b] using test)⟩
  obtain ⟨t,le,ok,value⟩:=execute D T b xs owns
  exact ⟨t,le,ok,by rw [value,List.all_eq_true];simp [b]⟩
end Paper7.CircuitLanguages.Preparation.Batch
#print axioms Paper7.CircuitLanguages.Preparation.Batch.from_decider
