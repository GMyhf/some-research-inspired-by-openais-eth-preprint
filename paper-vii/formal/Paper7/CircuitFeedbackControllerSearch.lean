import Paper7.CircuitFeedbackControllerCount

namespace Paper7.CircuitBlocks.Feedback.Controller
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open Walsh.Replay

theorem search_step (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (o:Fin g) (xs:List Bool)
    (s:Site l v w g) (len:xs.length=w+g) (src:Frame l v m p o) (seen:Search.Holds l v m xs) (off:m (l.found.eval v)=false):
    let out:=rows 0 m ((program l).rows v);let ok:=Search.judge p (l.height.eval v) xs;let mv:=Successor.move (l.limit.eval v) xs
    out 0=(!ok && !mv.1) ∧ out (l.found.eval v)=ok ∧ out ((flag l).eval v)=ok ∧
    Search.Holds l v out (if ok then xs else mv.2) ∧ Frame l v out p o ∧ Cleared l v out:=by
  let yes:=(plan l).advance (word l) (total l) (tallies l);let c:=(ceiling l).eval v;let f:=l.found.eval v;let b:=(flag l).eval v
  obtain ⟨pos,bank,head,low,_⟩:=s.ordering
  have flt:f<b:=by change f+1+(w+g)=b at bank;omega
  have blt:b<c:=by change b+1=(total l).eval v at head;change (total l).eval v≤c at low;omega
  obtain ⟨z,pre,output⟩:=no_run yes (seek l) l.found (ceiling l) v m (flt.trans blt) off
  obtain ⟨stop,found,pin,hold,frame,clear⟩:=seek_result l v z p o xs s len (src.lower s pre) (holds_lower s len seen pre)
  let ok:=Search.judge p (l.height.eval v) xs;let mv:=Successor.move (l.limit.eval v) xs
  have equal:(if ok then xs else mv.2).length=w+g:=by cases ok <;>simp only [Bool.false_eq_true,if_false,if_true,mv,Successor.length_move,len]
  exact ⟨(output 0 (by change 0<c;change 0<f at pos;omega)).trans stop,(output f (flt.trans blt)).trans found,
    (output b blt).trans pin,holds_lower s equal hold output,frame.lower s output,fun i lo hi=>(output i hi).trans (clear i lo hi)⟩

structure Located (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (o:Fin g) (z:Option (List Bool)):Prop where
  frame:Frame l v m p o
  clear:Cleared l v m
  found:m (l.found.eval v)=z.isSome
  pin:m ((flag l).eval v)=z.isSome
  stop:m 0= !z.isSome
  holds:∀xs,z=some xs → Search.Holds l v m xs

theorem search_trace (l:Search.Layout k) (v:Fin k→ℕ) (p:Graph w g) (o:Fin g) (s:Site l v w g) (cs:List (List Bool))
    (curr:List Bool) (path:Successor.Route (Successor.next_ (l.limit.eval v)) (some curr) cs none)
    (sizes:∀x∈cs,x.length=w+g) (m:ℤ→Bool) (src:Frame l v m p o) (flags:Search.Holds l v m curr) (off:m (l.found.eval v)=false):
    let f:=Search.judge p (l.height.eval v);let I:=iterateRows ((program l).rows v) m
    ∃t,t+1≤cs.length ∧ (∀j < t,I (j+1) 0=false) ∧ Located l v (I (t+1)) p o (cs.find? f):=by
  induction cs generalizing curr m with
  | nil=>cases path
  | cons head rest ih=>
    cases path with
    | @tick _ _ next _ step_ tail_=>
      let r:=(program l).rows v;let m1:=rows 0 m r;let f:=Search.judge p (l.height.eval v);let q:=l.limit.eval v
      have len:=sizes head (List.mem_cons_self ..)
      obtain ⟨stop,yes,pin,hold,frame,clear⟩:=search_step l v m p o head s len src flags off
      change m1 0=(!f head && !(Successor.move q head).1) at stop
      change m1 (l.found.eval v)=f head at yes;change m1 ((flag l).eval v)=f head at pin
      change Search.Holds l v m1 (if f head then head else (Successor.move q head).2) at hold
      cases ok:f head with
      | true=>
        refine ⟨0,by simp,by intro j hj;omega,?_⟩
        change Located l v m1 p o ((head::rest).find? f);simp only [List.find?_cons,ok]
        refine ⟨frame,clear,yes.trans ok,pin.trans ok,by simpa only [ok,Bool.not_true,Bool.false_and] using stop,?_⟩
        intro xs eq;cases eq;simpa only [ok,if_true] using hold
      | false=>
        have trail:∀x∈rest,x.length=w+g:=fun x hx=>sizes x (List.mem_cons_of_mem _ hx)
        cases movable:(Successor.move q head).1 with
        | false=>
          have none_:Successor.next_ q head=none:=by simp only [Successor.next_,movable,Bool.false_eq_true,if_false]
          have no_:next=none:=step_.symm.trans none_
          rw [no_] at tail_;have last_:=Search.no_entries tail_;subst rest
          refine ⟨0,by simp,by intro j hj;omega,?_⟩
          change Located l v m1 p o ([head].find? f);simp only [List.find?_cons,ok,List.find?_nil]
          exact ⟨frame,clear,yes.trans ok,pin.trans ok,by simpa only [ok,movable,Bool.not_false,Bool.true_and] using stop,fun _ eq=>by cases eq⟩
        | true=>
          let nx:=(Successor.move q head).2
          have step:Successor.next_ q head=some nx:=by simp only [Successor.next_,movable,if_true,nx]
          have at_:next=some nx:=step_.symm.trans step;rw [at_] at tail_
          have more:m1 0=false:=by simpa only [ok,movable,Bool.not_true,Bool.not_false,Bool.true_and] using stop
          obtain ⟨t,clock,early,result⟩:=ih nx tail_ trail m1 frame (by simpa only [ok,Bool.false_eq_true,if_false] using hold) (yes.trans ok)
          refine ⟨t+1,by simp only [List.length_cons];omega,?_,?_⟩
          · intro j hj;cases j with
            | zero=>exact more
            | succ j=>rw [Search.shift_run];exact early j (by omega)
          · change Located l v (iterateRows r m ((t+1)+1)) p o ((head::rest).find? f)
            rw [List.find?_cons,ok,Search.shift_run];exact result

end Paper7.CircuitBlocks.Feedback.Controller
#print axioms Paper7.CircuitBlocks.Feedback.Controller.search_step
#print axioms Paper7.CircuitBlocks.Feedback.Controller.search_trace

