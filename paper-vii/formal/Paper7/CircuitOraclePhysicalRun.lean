import Paper7.CircuitOraclePhysicalSequential

/-! Ordinary preprocessing reaches its earliest stop, consumes exactly
one switch, and then runs the same callee on the same oracle. The
elapsed time carried into each later query is the global elapsed time. -/
namespace Paper7.CircuitLanguages.Relativized.Handoff
open WordSimulation.MultiTape Sequential Preparation

theorem left_run (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k)
    (A : Word→Bool) (t : ℕ) (b : Fin r→Bool) (C : Config q k 2)
    (active : ∀j<t,L.table[code (read (run L C j))]≠none) :
    (machine L lc R).execute A 0 (leftState b C) t=leftState b (run L C t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [Machine.execute_add,ih (fun j hj=>active j (by omega))]
    change (machine L lc R).tick A (0+t) (leftState b (run L C t))=leftState b (WordSimulation.MultiTape.step L (run L C t))
    rw [left_tick,Sequential.step_left _ _ _ _ _ (active t (by omega))]

theorem right_run (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k)
    (A : Word→Bool) (elapsed len : ℕ) (a : Fin q→Bool) (C : Config r k 2) :
    (machine L lc R).execute A elapsed (rightState a C) len=rightState a (R.execute A elapsed C len) := by
  induction len generalizing C elapsed with
  | zero=>rfl
  | succ n ih=>rw [Machine.execute,Machine.execute,right_tick,ih]

theorem through (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k)
    (A : Word→Bool) (n u : ℕ) (b : Fin r→Bool) (C : Config q k 2)
    (stop : L.table[code (read (run L C n))]=none) :
    ∃s≤n,(machine L lc R).execute A 0 (leftState b C) (s+1+u)=
      rightState (run L C n).register (R.execute A (s+1) (transfer R.control (run L C n)) u) := by
  obtain ⟨s,le,active,done,eq⟩ := earliest L C n stop
  let J := machine L lc R
  have switch_ : J.execute A 0 (leftState b C) (s+1)=rightState (run L C n).register (transfer R.control (run L C n)) := by
    rw [Machine.execute_add,left_run L lc R A s b C active]
    change J.tick A (0+s) (leftState b (run L C s))=_
    rw [left_tick,Sequential.switch _ _ _ _ _ done,eq]
  refine ⟨s,le,?_⟩
  rw [Machine.execute_add,switch_,Nat.zero_add,right_run]

theorem right_stop (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k)
    (a : Fin q→Bool) (C : Config r k 2) (stop : R.command C=.halt) :
    (machine L lc R).command (rightState a C)=.halt ∧
      (machine L lc R).readout (rightState a C)=R.readout C := by
  have done : (machine L lc R).command (rightState a C)=.halt := by rw [right_cmd,stop];rfl
  exact ⟨done,by rw [Machine.readout,done,Machine.readout,stop];exact registers_right ..⟩

end Paper7.CircuitLanguages.Relativized.Handoff
#print axioms Paper7.CircuitLanguages.Relativized.Handoff.through
