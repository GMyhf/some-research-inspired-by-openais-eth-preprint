import Paper7.OraclePostprocessMachine
import Paper7.CircuitOracleRelativeClasses

/-! The first phase switches at its actual earliest halt. Its complete
terminal media, every ordinary postprocessing step, and the final
stopped configuration are retained in one true execution. -/
namespace Paper7.CircuitLanguages.Relativized.Postprocess
open WordSimulation WordSimulation.MultiTape Sequential Preparation

theorem left_run (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (A : Word→Bool) (t : ℕ) (b : Fin r→Bool) (C : Config q k 2)
    (live : ∀j<t,L.command (L.execute A 0 C j)≠.halt):
    (machine L R rc out).execute A 0 (leftState b C) t=leftState b (L.execute A 0 C t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [Machine.execute_add,ih (fun j hj=>live j (by omega)),Machine.execute_add]
    simp only [Nat.zero_add]
    change (machine L R rc out).tick A t (leftState b (L.execute A 0 C t))=
      leftState b (L.tick A t (L.execute A 0 C t))
    exact left_tick L R rc out A t b _ (live t (by omega))

theorem right_run (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (A : Word→Bool) (elapsed u : ℕ) (a : Fin q→Bool) (C : Config r k 2):
    (machine L R rc out).execute A elapsed (rightState a C) u=rightState a (MultiTape.run R C u):=by
  induction u generalizing elapsed C with
  | zero=>rfl
  | succ u ih=>
    rw [Machine.execute,right_tick,ih]
    rw [show u+1=1+u by omega,Sequential.run_add]
    rfl

theorem earliest (L : Relativized.Machine q k) (A : Word→Bool) (C : Config q k 2) (n : ℕ)
    (halt : L.command (L.execute A 0 C n)=.halt):
    ∃s≤n,(∀j<s,L.command (L.execute A 0 C j)≠.halt) ∧
      L.command (L.execute A 0 C s)=.halt ∧ L.execute A 0 C s=L.execute A 0 C n:=by
  classical
  let evidence : ∃t,L.command (L.execute A 0 C t)=.halt:=⟨n,halt⟩
  let s:=Nat.find evidence
  have least : s≤n:=Nat.find_min' evidence halt
  have done_ : L.command (L.execute A 0 C s)=.halt:=Nat.find_spec evidence
  refine ⟨s,least,(fun j hj=>Nat.find_min evidence hj),done_,?_⟩
  have eq:n=s+(n-s):=by omega
  conv_rhs=>rw [eq,Machine.execute_add,L.stays A _ _ _ done_]

theorem through (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (A : Word→Bool) (n u : ℕ) (b : Fin r→Bool) (C : Config q k 2)
    (halt : L.command (L.execute A 0 C n)=.halt):
    ∃s≤n,(machine L R rc out).execute A 0 (leftState b C) (s+1+u)=
      rightState (L.execute A 0 C n).register
        (MultiTape.run R (transfer rc (L.execute A 0 C n)) u):=by
  obtain ⟨s,le,active,done_,same⟩:=earliest L A C n halt
  have switch_ : (machine L R rc out).execute A 0 (leftState b C) (s+1)=
      rightState (L.execute A 0 C n).register (transfer rc (L.execute A 0 C n)):=by
    rw [Machine.execute_add,left_run L R rc out A s b C active]
    simp only [Nat.zero_add]
    change (machine L R rc out).tick A s (leftState b (L.execute A 0 C s))=_
    rw [switched L R rc out A s b _ done_,same]
  refine ⟨s,le,?_⟩
  rw [Machine.execute_add,switch_,Nat.zero_add,right_run]

theorem initial (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (x : ReductionLanguages.Input):
    (machine L R rc out).initial x=leftState (fun _=>false) (L.initial x):=rfl

theorem completed (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (A : Word→Bool) (x : ReductionLanguages.Input) (n u : ℕ)
    (halt : L.command (L.execute A 0 (L.initial x) n)=.halt)
    (stop : R.table[MultiTape.code (read (MultiTape.run R (transfer rc (L.execute A 0 (L.initial x) n)) u))]=none):
    ∃t≤n+1+u,
      let S:=(machine L R rc out).execute A 0 ((machine L R rc out).initial x) t
      (machine L R rc out).command S=.halt ∧
      S=rightState (L.execute A 0 (L.initial x) n).register
        (MultiTape.run R (transfer rc (L.execute A 0 (L.initial x) n)) u):=by
  obtain ⟨s,le,path⟩:=through L R rc out A n u (fun _=>false) (L.initial x) halt
  refine ⟨s+1+u,by omega,?_,?_⟩
  · rw [initial,path];exact right_stop L R rc out _ _ stop
  · rw [initial];exact path

#print axioms completed
end Paper7.CircuitLanguages.Relativized.Postprocess
