import Paper7.CircuitLanguageBatchDecision

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open Relativized WordSimulation.MultiTape ReductionLanguages

def negateAction (v : Query 2 1 2→Bool):Action 2 1 2:=
  ⟨fun i=>if i=0 then true else !v (.inr (0,0)),fun i j=>v (.inr (i,j)),fun _=>1⟩
def negateTable (v : Query 2 1 2→Bool):Option (Action 2 1 2):=
  if v (.inl 0) then none else some (negateAction v)
def negateBit:Decider:=⟨2,1,⟨Vector.ofFn (fun j=>negateTable (decodeKey j))⟩,fun _=>false,1⟩

theorem fetched (s : Config 2 1 2):negateBit.machine.table[WordSimulation.MultiTape.code (read s)]=negateTable (read s):=by
  change (Vector.ofFn _)[(WordSimulation.MultiTape.code (read s)).val]=_
  rw [Vector.getElem_ofFn];exact congrArg negateTable (decode_code (read s))

theorem negate_run (b : Bool):let x:=Fields.word [b];let s:=run negateBit.machine (negateBit.initial x) 1
    negateBit.stopped s ∧ s.register negateBit.accept=(!b):=by
  let x:=Fields.word [b]
  let s:=negateBit.initial x
  have at_:negateBit.machine.table[WordSimulation.MultiTape.code (read s)]=some (negateAction (read s)):=(fetched s).trans rfl
  have eq:run negateBit.machine s 1=applyAction (negateAction (read s)) s:=by
    change applyAction ((negateBit.machine.table[WordSimulation.MultiTape.code (read s)]).getD _) s=_
    rw [at_];rfl
  change negateBit.stopped (run negateBit.machine s 1) ∧ (run negateBit.machine s 1).register negateBit.accept=_
  rw [eq];refine ⟨(fetched _).trans rfl,?_⟩
  change (!s.tape (0:Fin 1) 0 0)=(!b)
  exact congrArg Bool.not ((source_cells negateBit x (0:Fin 1) 0 0).trans ((if_pos rfl).trans (Counter.Tagged.at_first [] [] b).1))

def flip (D : Decider):=call (DecisionOutput.device D) (DecisionOutput.destination D) negateBit
def Actual (D : Decider) (x : Input) (b : Bool) (T : ℕ):Prop:=
  ∃t≤T,let s:=run D.machine (D.initial x) t
    D.stopped s ∧ s.register D.accept=b

theorem flipped (D : Decider) (x : Input) (b : Bool) (T : ℕ) (H:Actual D x b T):Actual (flip D) x (!b) (T+5):=by
  obtain ⟨t,ht,stop,value⟩:=H
  obtain ⟨u,hu,ready,home,cells⟩:=DecisionOutput.printed D x t stop
  rw [value] at cells
  obtain ⟨halt,neg⟩:=negate_run b
  obtain ⟨p,hp,done_,bit⟩:=called (DecisionOutput.device D) (DecisionOutput.destination D) negateBit x [b] u 1 ready home cells halt
  exact ⟨p,by omega,done_,bit.trans neg⟩

def anyMachine (D : Decider):=flip (Batch.machine (flip D))
def anyFee (qs : List Word) (T : ℕ→ℕ):=Batch.fee qs (fun n=>T n+5)+5

theorem negate_all {α : Type} (xs : List α) (f : α→Bool):(!(xs.all (fun x=> !f x)))=xs.any f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:f x <;>simp [h,ih]

theorem any_run (D : Decider) (qs : List Word) (f : Word→Bool) (T : ℕ→ℕ)
    (point:∀q∈qs,Actual D (Fields.word q) (f q) (T q.length)):
    Actual (anyMachine D) (Fields.word (Scratch.Map.records qs)) (qs.any f) (anyFee qs T):=by
  have run_:=Batch.execute (flip D) (fun n=>T n+5) (fun q=> !f q) qs (fun q h=>flipped D _ _ _ (point q h))
  have final_:=flipped (Batch.machine (flip D)) (Fields.word (Scratch.Map.records qs)) (qs.all (fun q=> !f q)) _ run_
  rw [negate_all] at final_;exact final_

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.any_run

