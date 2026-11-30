import Paper7.CircuitOraclePhysicalPlacement
import Paper7.WordMultiTapePlacedState

/-! An arbitrary physical background is preserved while the selected
oracle subroutine occupies its own tapes and reads the same query
medium at the same elapsed time. -/
namespace Paper7.CircuitLanguages.Relativized.Placed
open WordSimulation.MultiTape Placement
variable (T : Layout k K) (M : Relativized.Machine r k) (sep : (T.slot M.port).val≠0)
variable (background : Config r K 2) (A : Word→Bool)
local notation "put" => fill T (Layout.refl 2) background
theorem step_fill (t:ℕ) (C:Config r k 2) :
    (machine T M sep).tick A t (put C)=put (M.tick A t C) := by
  rw [Machine.tick,fetch,restrict_fill,Machine.tick]
  cases found:M.command C with
  | halt=>rfl
  | localOp a=>exact fill_action T (Layout.refl 2) background C a
  | ask x y=>
    simp only [mapped,tape,restrict_fill]
    split <;>exact fill_action T (Layout.refl 2) background C _
theorem execute_fill (t len:ℕ) (C:Config r k 2) :
    (machine T M sep).execute A t (put C) len=put (M.execute A t C len) := by
  induction len generalizing t C with
  | zero=>rfl
  | succ n ih=>rw [Machine.execute,Machine.execute,step_fill,ih]
end Paper7.CircuitLanguages.Relativized.Placed
#print axioms Paper7.CircuitLanguages.Relativized.Placed.execute_fill
