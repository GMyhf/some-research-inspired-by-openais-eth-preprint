import Paper7.CircuitFeedbackRound
import Paper7.QuadraticVerifierPhysicalReplayCycles

namespace Paper7.CircuitBlocks.Feedback.Search
open Boundary NativeBinary CapacityPatternsFinite
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem shift_run (r:List Row) (m:ℤ→Bool) (t:ℕ):iterateRows r m (t+1)=iterateRows r (rows 0 m r) t:=by
  induction t with
  | zero=>rfl
  | succ t ih=>exact congrArg (fun z=>rows 0 z r) ih

def Reports (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (n:ℕ):Option (List Bool)→Prop
  | none=>m (l.found.eval v)=false ∧ Holds l v m (List.replicate n false)
  | some xs=>m (l.found.eval v)=true ∧ Holds l v m xs

def judge (p:Graph w g) (h:ℕ) (xs:List Bool):Bool:=accepts p h (Successor.subset_ w g xs)

theorem no_entries {α:Type} {f:α→Option α} {xs:List α} {y:Option α} (r:Successor.Route f none xs y):xs=[]:=by cases r;rfl

theorem trace (l:Layout k) (v:Fin k→ℕ) (p:Graph w g) (valid:Valid l v w g) (cs:List (List Bool))
    (curr:List Bool) (path:Successor.Route (Successor.next_ (l.limit.eval v)) (some curr) cs none)
    (sizes:∀x∈cs,x.length=w+g) (m:ℤ→Bool) (raw:Body l v p m) (flags:Holds l v m curr):
    let f:=judge p (l.height.eval v);let I:=iterateRows ((round l).rows v) m
    ∃t,t+1≤cs.length ∧ (∀j < t,I (j+1) 0=false) ∧ I (t+1) 0=true ∧ Reports l v (I (t+1)) (w+g) (cs.find? f):=by
  induction cs generalizing curr m with
  | nil=>cases path
  | cons head rest ih=>
    cases path with
    | @tick _ _ next _ step_ tail_=>
      let r:=(round l).rows v;let m1:=rows 0 m r;let f:=judge p (l.height.eval v);let q:=l.limit.eval v
      have len:=sizes head (List.mem_cons_self ..)
      obtain ⟨stop,yes,hold,body⟩:=round_value l v m p head len valid raw flags
      change m1 0=(f head || !(Successor.move q head).1) at stop
      change m1 (l.found.eval v)=f head at yes
      change Holds l v m1 (if f head then head else (Successor.move q head).2) at hold
      cases ok:f head with
      | true=>
        refine ⟨0,by simp,by intro j hj;omega,?_,?_⟩
        · simpa only [ok,Bool.true_or] using stop
        · change Reports l v m1 (w+g) ((head::rest).find? f)
          simp only [List.find?_cons,ok,Reports];exact ⟨yes.trans ok,by simpa only [ok,if_true] using hold⟩
      | false=>
        have trail:∀x∈rest,x.length=w+g:=fun x hx=>sizes x (List.mem_cons_of_mem _ hx)
        cases movable:(Successor.move q head).1 with
        | false=>
          have none_:Successor.next_ q head=none:=by simp only [Successor.next_,movable,Bool.false_eq_true,if_false]
          have no_:next=none:=step_.symm.trans none_
          rw [no_] at tail_;have last_:=no_entries tail_;subst rest
          refine ⟨0,by simp,by intro j hj;omega,?_,?_⟩
          · simpa only [ok,movable,Bool.not_false,Bool.false_or] using stop
          · change Reports l v m1 (w+g) ([head].find? f)
            simp only [List.find?_cons,ok,List.find?_nil,Reports]
            exact ⟨yes.trans ok,by simpa only [ok,Bool.false_eq_true,if_false,Successor.quiet q head movable,len] using hold⟩
        | true=>
          let nx:=(Successor.move q head).2
          have step:Successor.next_ q head=some nx:=by simp only [Successor.next_,movable,if_true,nx]
          have at_:next=some nx:=step_.symm.trans step
          rw [at_] at tail_
          have more:m1 0=false:=by simpa only [ok,movable,Bool.not_true,Bool.false_or] using stop
          obtain ⟨t,clock,early,final_,result⟩:=ih nx tail_ trail m1 body (by simpa only [ok,Bool.false_eq_true,if_false] using hold)
          refine ⟨t+1,by simp only [List.length_cons];omega,?_,?_,?_⟩
          · intro j hj;cases j with
            | zero=>exact more
            | succ j=>rw [shift_run];exact early j (by omega)
          · rw [shift_run];exact final_
          · change Reports l v (iterateRows r m ((t+1)+1)) (w+g) ((head::rest).find? f)
            rw [List.find?_cons,ok,shift_run];exact result

def choice (p:Graph w g) (k h:ℕ):=(Successor.order (w+g) k).find? (judge p h)

theorem complete_ (l:Layout k) (v:Fin k→ℕ) (p:Graph w g) (m:ℤ→Bool) (ok:Valid l v w g)
    (raw:Body l v p m) (initial:Holds l v m (List.replicate (w+g) false)):
    let I:=iterateRows ((round l).rows v) m
    ∃t,t+1≤volume (w+g) (l.limit.eval v) ∧ (∀j < t,I (j+1) 0=false) ∧ I (t+1) 0=true ∧
      Reports l v (I (t+1)) (w+g) (choice p (l.limit.eval v) (l.height.eval v)):=by
  simpa only [Successor.order_length] using trace l v p ok _ _ (Successor.whole (w+g) (l.limit.eval v))
    (fun x hx=>Successor.word_length _ _ x hx) m raw initial

end Paper7.CircuitBlocks.Feedback.Search
#print axioms Paper7.CircuitBlocks.Feedback.Search.trace
#print axioms Paper7.CircuitBlocks.Feedback.Search.complete_

