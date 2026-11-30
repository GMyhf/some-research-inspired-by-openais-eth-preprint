import Paper7.OrdinaryMenuOracleSubroutine
import Paper7.CircuitOraclePhysicalTime

/-! The joined machine can make repeated genuine calls. The callee's
query instructions see the same global elapsed clock as the caller.
The return consumes a local step at the earliest callee halt. -/
namespace Paper7.CircuitLanguages.Relativized.Returning
open WordSimulation.MultiTape Sequential Preparation
variable {q r k:ℕ} (I:Subroutine.Interface q r) (L:WordSimulation.MultiTape.Machine q k 2)
  (lc:Fin q→Bool) (accept:Fin q) (R:Relativized.Machine r k) (A:Word→Bool)
local notation "M" => machine I L lc accept R

theorem left_run (elapsed len:ℕ) (b:Fin r→Bool) (C:Config q k 2)
    (active:∀j<len,L.table[code (read (run L C j))]≠none) :
    (M).execute A elapsed (leftState b C) len=leftState b (run L C len) := by
  induction len with
  | zero=>rfl
  | succ n ih=>
    rw [Machine.execute_add,ih (fun j hj=>active j (by omega))]
    change (M).tick A (elapsed+n) (leftState b (run L C n))=leftState b (step L (run L C n))
    rw [from_left,Subroutine.step_left _ _ _ _ _ (active n (by omega))]

theorem right_run (elapsed len:ℕ) (a:Fin q→Bool) (C:Config r k 2)
    (active:∀j<len,R.command (R.execute A elapsed C j)≠.halt) :
    (M).execute A elapsed (rightState a C) len=rightState a (R.execute A elapsed C len) := by
  induction len with
  | zero=>rfl
  | succ n ih=>
    rw [Machine.execute_add,ih (fun j hj=>active j (by omega)),Machine.execute_add]
    exact right_tick I L lc accept R A _ _ _ (active n (by omega))

theorem first_stop (elapsed len:ℕ) (C:Config r k 2) (stop:R.command (R.execute A elapsed C len)=.halt) :
    ∃s≤len,(∀j<s,R.command (R.execute A elapsed C j)≠.halt) ∧
      R.command (R.execute A elapsed C s)=.halt ∧ R.execute A elapsed C s=R.execute A elapsed C len := by
  classical
  let h:∃s,R.command (R.execute A elapsed C s)=.halt:=⟨len,stop⟩
  let s:=Nat.find h
  have le_:s≤len:=Nat.find_min' h stop
  have at_:R.command (R.execute A elapsed C s)=.halt:=Nat.find_spec h
  refine ⟨s,le_,fun j hj=>Nat.find_min h hj,at_,?_⟩
  symm
  calc
    R.execute A elapsed C len=R.execute A elapsed C (s+(len-s)):=by rw [Nat.add_sub_of_le le_]
    _=R.execute A elapsed C s:=by rw [Machine.execute_add,Machine.stays _ _ _ _ _ at_]

theorem through (elapsed len:ℕ) (b:Fin r→Bool) (C:Config q k 2)
    (stop:L.table[code (read C)]=none) (call_:I.calling C.register=true)
    (done:R.command (R.execute A (elapsed+1) (Subroutine.enter I C) len)=.halt) :
    let Z:=R.execute A (elapsed+1) (Subroutine.enter I C) len
    ∃s≤len+2,(M).execute A elapsed (leftState b C) s=leftState Z.register (Subroutine.leave I C.register Z) := by
  obtain ⟨s,h,live,halt,equal⟩:=first_stop R A (elapsed+1) len (Subroutine.enter I C) done
  refine ⟨1+s+1,by omega,?_⟩
  have begin_:(M).execute A elapsed (leftState b C) 1=rightState C.register (Subroutine.enter I C):=
    entered I L lc accept R A elapsed b C stop call_
  rw [Machine.execute_add (M) A _ _ (1+s) 1,Machine.execute_add (M) A _ _ 1 s,begin_,
    right_run I L lc accept R A _ s _ _ live]
  change (M).tick A _ (rightState C.register _) = _
  rw [returned I L lc accept R A _ _ _ halt,equal]

theorem approach (elapsed len:ℕ) (b:Fin r→Bool) (C:Config q k 2)
    (stop:L.table[code (read (run L C len))]=none) :
    ∃s≤len,(M).execute A elapsed (leftState b C) s=leftState b (run L C len) := by
  obtain ⟨s,le_,active,_,equal⟩:=Sequential.earliest L C len stop
  exact ⟨s,le_,(left_run I L lc accept R A elapsed s b C active).trans (congrArg (leftState b) equal)⟩
end Paper7.CircuitLanguages.Relativized.Returning
#print axioms Paper7.CircuitLanguages.Relativized.Returning.through
#print axioms Paper7.CircuitLanguages.Relativized.Returning.approach
