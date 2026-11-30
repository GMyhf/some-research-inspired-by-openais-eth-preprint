import Paper7.CircuitFeedbackControllerResult

namespace Paper7.CircuitBlocks.Feedback.Controller
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation CapacityPatternsFinite
open QuadraticVerifier.RankReduction.Physical WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open Walsh.Replay

theorem completed (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (o:Fin g) (site:Site l v w g)
    (src:Frame l v m p o) (start_:Search.Holds l v m (List.replicate (w+g) false)) (off:m (l.found.eval v)=false):
    let I:=iterateRows ((program l).rows v) m;let K:=l.limit.eval v;let H:=l.height.eval v;let count:=Nat.card {x:Fin w→Bool//p.run (Gate.value x) o=true}
    ∃t,t+1≤volume (w+g) K+2^(H+K) ∧ (∀j<t,I (j+1) 0=false) ∧ I (t+1) 0=true ∧
      view (I (t+1)) ((flag l).eval v) ((outputWidth l).eval v)=outputBits w count (Search.choice p K H).isSome:=by
  let rs:=(program l).rows v;let I:=iterateRows rs m;let K:=l.limit.eval v;let H:=l.height.eval v;let N:=2^(H+K)
  let Z:=Search.choice p K H;let n:=w+g;let val_:=Nat.card {x:Fin w→Bool//p.run (Gate.value x) o=true}
  obtain ⟨u,sz,early,found⟩:=search_trace l v p o site _ _ (Successor.whole n K) (fun x hx=>Successor.word_length n K x hx) m src start_ off
  rw [Successor.order_length] at sz
  change Located l v (I (u+1)) p o Z at found
  change ∃t,t+1≤volume n K+N ∧ (∀j<t,I (j+1) 0=false) ∧ I (t+1) 0=true ∧ view (I (t+1)) _ _=outputBits w val_ Z.isSome
  cases eq:Z with
  | none=>
    rw [eq] at found
    obtain ⟨stop,file_⟩:=absent_run l v (I (u+1)) p o site found val_
    exact ⟨u,sz.trans (Nat.le_add_right ..),early,stop,file_⟩
  | some xs=>
    rw [eq] at found
    obtain ⟨more,steps,bits⟩:=accepted_run l v (I (u+1)) p o xs site eq found
    have run (j:ℕ):I ((u+1)+j)=iterateRows rs (I (u+1)) j:=after rs m (u+1) j
    have pos:0<N:=Nat.two_pow_pos _
    have rounds (j:ℕ) (lo:j<N):I ((u+1)+(j+1)) 0=decide (j+1=N):=by rw [run];exact steps j lo
    have result:view (I ((u+1)+N)) ((flag l).eval v) ((outputWidth l).eval v)=outputBits w val_ true:=by rw [run];exact bits
    refine ⟨u+N,by omega,?_,?_,?_⟩
    · intro j bound
      by_cases left:j<u
      · exact early j left
      by_cases last_:j=u
      · subst j;exact more
      let i:=j-(u+1)
      have ix:i+1<N:=by dsimp [i];omega
      have at_:j+1=(u+1)+(i+1):=by dsimp [i];omega
      rw [at_,rounds i (by omega),decide_eq_false_iff_not.mpr (by omega)]
    · have last_:N-1+1=N:=by omega
      have end_:I ((u+1)+(N-1+1)) 0=true:=(rounds (N-1) (by omega)).trans (decide_eq_true last_)
      rwa [show (u+1)+(N-1+1)=(u+N)+1 by omega] at end_
    · rwa [show (u+1)+N=(u+N)+1 by omega] at result

theorem original_steps (p:Graph w g) (o:Fin g) (k h:ℕ) (kb:k≤w+g) (hb:h≤w):
    let xs:=Search.source p o;let v:=Search.values xs.length w g (Code.width w g) k h;let m:=memory (false::xs)
    let I:=iterateRows ((program Search.original).rows v) m;let Count:=Nat.card {x:Fin w→Bool//p.run (Gate.value x) o=true}
    ∃t,t+1≤volume (w+g) k+2^(h+k) ∧ (∀j<t,I (j+1) 0=false) ∧ I (t+1) 0=true ∧
      view (I (t+1)) ((flag Search.original).eval v) ((outputWidth Search.original).eval v)=outputBits w Count (Search.choice p k h).isSome:=by
  let xs:=Search.source p o;let v:=Search.values xs.length w g (Code.width w g) k h;let m:=memory (false::xs)
  obtain ⟨valid,raw,init,_⟩:=Search.shape p o k h
  obtain ⟨fits,ptr⟩:=original_pointer p o k h
  have off:m (Search.original.found.eval v)=false:=by
    change m (xs.length+1:ℕ)=false
    exact memory_blank _ _ (Or.inr (by simp only [List.length_cons,Int.natCast_succ];omega))
  exact completed Search.original v m p o ⟨valid,kb,hb,fits⟩ ⟨raw,ptr⟩ init off

end Paper7.CircuitBlocks.Feedback.Controller
#print axioms Paper7.CircuitBlocks.Feedback.Controller.completed
#print axioms Paper7.CircuitBlocks.Feedback.Controller.original_steps

