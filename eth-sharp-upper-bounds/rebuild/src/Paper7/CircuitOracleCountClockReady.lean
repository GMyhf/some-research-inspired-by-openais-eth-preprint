import Paper7.CircuitOracleCountStreamsRun

/-! A written address is always within the true elapsed clock.
This invariant is propagated through arbitrary repeated ordinary oracle
calls, including the scratch tape used by the next submission. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Streams
open WordSimulation.MultiTape

theorem tick_ready (M : Relativized.Machine q k) (A : Word→Bool) (e : ℕ) (C : Config q k 2)
    (good : M.Ready C e) : M.Ready (M.tick A e C) (e+1) := by
  rw [Machine.tick]
  cases M.command C with
  | halt=>exact ⟨good.1.trans (by omega),fun i hi=>good.2 i (by omega)⟩
  | localOp a=>exact M.ready_action C e good a
  | ask no yes=>exact M.ready_action C e good _

theorem elapsed_ready (M : Relativized.Machine q k) (A : Word→Bool) (e : ℕ) (C : Config q k 2) (t : ℕ)
    (good : M.Ready C e) : M.Ready (M.execute A e C t) (e+t) := by
  induction t generalizing C e with
  | zero=>exact good
  | succ t ih=>
    have h := ih (e+1) (M.tick A e C) (tick_ready M A e C good)
    convert h using 1;omega

theorem within (c : Code r p) (x : Input) (A : Word→Bool) (t : ℕ) (s : State r p) (out : Word)
    (path : (machine c).execute A 0 ((machine c).initial x) t=active x s out) : s.reversed.length≤t := by
  have ready := elapsed_ready (machine c) A 0 ((machine c).initial x) t ((machine c).ready_initial x)
  rw [path,Nat.zero_add] at ready
  have head := ready.1
  change (extend ((physical x s).head) (out.length:ℤ) (port r).castSucc)≤(t:ℤ) at head
  rw [inside,port_head] at head
  exact_mod_cast head

end Paper7.CircuitLanguages.Relativized.Counter.Streams
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Streams.within
