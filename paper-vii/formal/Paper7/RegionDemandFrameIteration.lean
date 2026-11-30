import Paper7.RegionDemandSplitCharge
/-! Tail iteration of a split call site. The last actual update returns
its output and each other update advances with the new source file.
The number of loop rounds affects the time but not the stack depth. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open Suspend

def after (here n j:ℕ) (src:ℕ→Word) (out:Word):Event:=
  if j+1=n then .complete out else .advance (enter here (src (j+1)))

theorem iterated (R:Routine) (here to_ n M W P F level:ℕ) (src req ans:ℕ→Word) (out:Word) (pos:0<n)
    (steps:∀j<n,One R M W P (enter here (src j)) (call to_ here (req j) (src j)) ∧
      One R M W P (back here (src j) (ans j)) (after here n j src out))
    (child:∀j<n,Run R M W F level (enter to_ (req j)) (ans j)):
    Run R M W (n*(2*P+F)) (level+1) (enter here (src 0)) out:=by
  let fee:=2*P+F
  have tail (j r:ℕ) (remain:n-j=r) (live:j<n):Run R M W (r*fee) (level+1) (enter here (src j)) out:=by
    induction r generalizing j with
    | zero=>omega
    | succ r ih=>
      obtain ⟨opening,closing⟩:=steps j live;have inner:=child j live
      by_cases last:j+1=n
      · rw [after,if_pos last] at closing
        have complete:=descend opening inner (done closing)
        apply complete.weaken _ (max_le le_rfl (Nat.zero_le _))
        have exhausted:r=0:=by omega
        rw [exhausted,Nat.zero_add,Nat.one_mul];dsimp only [fee];omega
      · have more:j+1<n:=by omega
        rw [after,if_neg last] at closing
        have next:=ih (j+1) (by omega) more
        have complete:=descend opening inner (advance closing next)
        apply complete.weaken _ (max_le le_rfl le_rfl)
        rw [Nat.succ_mul];dsimp only [fee];omega
  exact tail 0 n (Nat.sub_zero _) pos

end Paper7.RegionHierarchy.Deployment.Demand.Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Frames.iterated
