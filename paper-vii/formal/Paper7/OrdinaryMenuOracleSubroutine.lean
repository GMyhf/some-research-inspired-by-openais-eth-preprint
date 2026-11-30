import Paper7.CircuitOraclePhysicalSequential
import Paper7.WordMultiTapeSubroutine

/-! A physical oracle callee returns to the saved ordinary caller.
The joined transition table delegates a query only when the live
callee itself reaches its actual query instruction. -/
namespace Paper7.CircuitLanguages.Relativized.Returning
open WordSimulation.MultiTape Sequential Preparation
variable {q r k:ℕ} (I:Subroutine.Interface q r) (L:WordSimulation.MultiTape.Machine q k 2)
  (lc:Fin q→Bool) (accept:Fin q) (R:Relativized.Machine r k)
def lifted (a:Fin q→Bool) (t:Action r k 2) : Action (q+r+1) k 2 :=
  ⟨registers true a t.register,t.write,t.move⟩
def entry (v:Query (q+r+1) k 2→Bool) : Command (q+r+1) k :=
  let ordinary:=Handoff.localCommand (Subroutine.command I L (erase R) v)
  if v (.inl (Fin.last (q+r))) then
    match R.table[code (rightQuery v)] with
    | .ask n y=>.ask (lifted (fun i=>v (.inl (leftRef i))) n) (lifted (fun i=>v (.inl (leftRef i))) y)
    | _=>ordinary
  else ordinary
def machine : Relativized.Machine (q+r+1) k :=
  ⟨Vector.ofFn (fun i=>entry I L R (decodeKey i)),R.port,R.separate,registers false lc (fun _=>false),leftRef accept⟩
local notation "M" => machine I L lc accept R
local notation "D" => Subroutine.machine I L (erase R)
theorem fetched (C:Config (q+r+1) k 2) : (M).command C=entry I L R (read C) := by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]
private theorem ordinary_tick (A:Word→Bool) (t:ℕ) (C:Config (q+r+1) k 2)
    (equal:(M).command C=Handoff.localCommand (Subroutine.command I L (erase R) (read C))) :
    (M).tick A t C=step D C := by
  rw [Machine.tick,equal]
  cases cmd:Subroutine.command I L (erase R) (read C) with
  | none=>exact (halted _ _ ((Subroutine.fetched ..).trans cmd)).symm
  | some a=>
    change applyAction a C=step D C
    rw [step,result,Subroutine.fetched,cmd];rfl
theorem from_left (A:Word→Bool) (t:ℕ) (b:Fin r→Bool) (C:Config q k 2) :
    (M).tick A t (leftState b C)=step D (leftState b C) := by
  apply ordinary_tick
  rw [fetched,entry]
  have mark:read (leftState b C) (.inl (Fin.last (q+r)))=false:=by simp [WordSimulation.MultiTape.read,leftState]
  rw [mark];rfl
theorem left_stopped (b:Fin r→Bool) (C:Config q k 2) (stop:L.table[code (read C)]=none)
    (final_:I.calling C.register=false) : (M).command (leftState b C)=.halt := by
  rw [fetched,entry,show read (leftState b C) (.inl (Fin.last (q+r)))=false by simp [WordSimulation.MultiTape.read,leftState]]
  change Handoff.localCommand (Subroutine.command I L (erase R) (read (leftState b C)))=.halt
  rw [←Subroutine.fetched,Subroutine.caller_stopped _ _ _ _ _ stop final_]
  rfl

private theorem from_right {a:Fin q→Bool} {C:Config r k 2} {e:Option (Action r k 2)}
    (local_:R.command C=Handoff.localCommand e) :
    (M).command (rightState a C)=Handoff.localCommand (Subroutine.command I L (erase R) (read (rightState a C))) := by
  rw [fetched,entry,show read (rightState a C) (.inl (Fin.last (q+r)))=true by simp [WordSimulation.MultiTape.read,rightState]]
  simp only [if_true,query_right]
  change (match R.command C with | .ask n y=>_ | _=>_)=_
  rw [local_];cases e <;>rfl
private theorem right_scan (a:Fin q→Bool) (C:Config r k 2) (i t:ℕ) :
    (M).scan (rightState a C) i t=R.scan C i t := by
  induction t generalizing i with
  | zero=>rfl
  | succ t ih=>
    simp only [Machine.scan]
    change (if C.tape R.port (i:ℤ) 1 then C.tape R.port (i:ℤ) 0::_ else [])=_
    rw [ih]

theorem right_tick (A:Word→Bool) (t:ℕ) (a:Fin q→Bool) (C:Config r k 2) (active:R.command C≠.halt) :
    (M).tick A t (rightState a C)=rightState a (R.tick A t C) := by
  cases eq:R.command C with
  | halt=>exact False.elim (active eq)
  | localOp u=>
    have act:(erase R).table[code (read C)]≠none:=by rw [erased_table,eq];exact Option.some_ne_none _
    have go:=from_right I L lc accept R (a:=a) (e:=some u) eq
    rw [ordinary_tick I L lc accept R A t _ go,Subroutine.step_right I L (erase R) a C act]
    rw [Machine.tick,eq,step,result,erased_table,eq];rfl
  | ask n y=>
    have act:(M).command (rightState a C)=.ask (lifted a n) (lifted a y):=by
      rw [fetched,entry,show read (rightState a C) (.inl (Fin.last (q+r)))=true by simp [WordSimulation.MultiTape.read,rightState]]
      simp only [↓reduceIte,query_right]
      have val_:R.table[code (read C)]=.ask n y:=eq
      rw [val_]
      simp [WordSimulation.MultiTape.read,rightState]
    simp only [Machine.tick,act,eq,right_scan]
    cases A (R.scan C 0 t) <;>rfl
theorem entered (A:Word→Bool) (t:ℕ) (b:Fin r→Bool) (C:Config q k 2)
    (stop:L.table[code (read C)]=none) (call_:I.calling C.register=true) :
    (M).tick A t (leftState b C)=rightState C.register (Subroutine.enter I C) := by
  rw [from_left,Subroutine.step_enter _ _ _ _ _ stop call_]
theorem returned (A:Word→Bool) (t:ℕ) (a:Fin q→Bool) (C:Config r k 2) (stop:R.command C=.halt) :
    (M).tick A t (rightState a C)=leftState C.register (Subroutine.leave I a C) := by
  have go:=from_right I L lc accept R (a:=a) (e:=none) stop
  rw [ordinary_tick I L lc accept R A t _ go]
  apply Subroutine.step_leave
  rw [erased_table,stop];rfl
end Paper7.CircuitLanguages.Relativized.Returning
#print axioms Paper7.CircuitLanguages.Relativized.Returning.right_tick
#print axioms Paper7.CircuitLanguages.Relativized.Returning.returned
