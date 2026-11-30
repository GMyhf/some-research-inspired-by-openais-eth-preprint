import Paper7.OrdinaryMenuOracleInvocation
import Paper7.NativeDfsCallbackTravel

/-! Emit an arbitrary already verified caller segment up to its first
halt. A segment ending in a live configuration has no earlier halt.
The result keeps every byte of the target configuration. -/
namespace Paper7.WordSimulation.MultiTape.Subroutine
open Sequential
theorem prefix_run (I:Interface q r) (L:Machine q k b) (R:Machine r k b) (v:Fin r→Bool)
    (C:Config q k b) (n:ℕ):
    ∃t≤n,run (machine I L R) (leftState v C) t=leftState v (run L C n):=by
  by_cases e:L.table[code (read (run L C n))]=none
  · obtain ⟨s,le_,live,_,same⟩:=earliest L C n e
    exact ⟨s,le_,(left_until I L R v C s live).trans (congrArg (leftState v) same)⟩
  · apply Exists.intro n
    refine ⟨le_rfl,left_until I L R v C n ?_⟩
    intro j less stop
    have same:run L C n=run L C j:=by
      rw [show n=j+(n-j) by omega,run_add,halted_run L _ stop]
    exact e (same.symm ▸ stop)
end Paper7.WordSimulation.MultiTape.Subroutine
namespace Paper7.CircuitLanguages.Relativized.Returning
open WordSimulation.MultiTape Sequential Preparation
theorem prefix_run {q r k:ℕ} (I:Subroutine.Interface q r) (L:WordSimulation.MultiTape.Machine q k 2)
    (lc:Fin q→Bool) (accept:Fin q) (R:Relativized.Machine r k) (A:Word→Bool)
    (elapsed n:ℕ) (v:Fin r→Bool) (C:Config q k 2):
    ∃t≤n,(machine I L lc accept R).execute A elapsed (leftState v C) t=leftState v (run L C n):=by
  by_cases e:L.table[code (read (run L C n))]=none
  · exact approach I L lc accept R A elapsed n v C e
  · refine ⟨n,le_rfl,left_run I L lc accept R A elapsed n v C ?_⟩
    intro j less stop
    have same:run L C n=run L C j:=by
      rw [show n=j+(n-j) by omega,run_add,halted_run L _ stop]
    exact e (same.symm ▸ stop)
end Paper7.CircuitLanguages.Relativized.Returning
#print axioms Paper7.WordSimulation.MultiTape.Subroutine.prefix_run
#print axioms Paper7.CircuitLanguages.Relativized.Returning.prefix_run
