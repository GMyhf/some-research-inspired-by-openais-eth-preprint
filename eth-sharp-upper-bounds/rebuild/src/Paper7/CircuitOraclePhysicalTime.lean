import Paper7.CircuitOracleLanguage

/-! Starting a called oracle machine later in global time cannot expose
an additional query bit. Its physically prepared query tape is blank
outside the range reachable by its own head. -/
namespace Paper7.CircuitLanguages.Relativized.Machine
open WordSimulation.MultiTape

theorem tick_ready (M : Relativized.Machine q k) (A : Word→Bool) (C : Config q k 2) (t : ℕ)
    (ready : M.Ready C t) : M.Ready (M.tick A t C) (t+1) := by
  cases H : M.command C with
  | halt=>rw [tick,H];change M.Ready C (t+1);exact ⟨by have h:=ready.1;omega,fun i hi=>ready.2 i (by omega)⟩
  | localOp a=>rw [tick,H];exact M.ready_action C t ready a
  | ask a b=>rw [tick,H];exact M.ready_action C t ready _

theorem later_tick (M : Relativized.Machine q k) (A : Word→Bool) (C : Config q k 2) (t d : ℕ)
    (ready : M.Ready C t) : M.tick A (t+d) C=M.tick A t C := by
  cases H : M.command C with
  | halt | localOp =>simp only [tick,H]
  | ask a b=>simp only [tick,H,M.written_query C t d ready]

theorem later (M : Relativized.Machine q k) (A : Word→Bool) (C : Config q k 2) (t d len : ℕ)
    (ready : M.Ready C t) : M.execute A (t+d) C len=M.execute A t C len := by
  induction len generalizing C t with
  | zero=>rfl
  | succ n ih=>
    rw [execute,execute,M.later_tick A C t d ready,show t+d+1=t+1+d by omega]
    exact ih _ _ (M.tick_ready A C t ready)

end Paper7.CircuitLanguages.Relativized.Machine
#print axioms Paper7.CircuitLanguages.Relativized.Machine.later
