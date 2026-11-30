import Paper7.RegionDemandGroundRoutine
/-! The full adaptive ground dialogue on the same indexed stack that
stores D1, D2 and regional callers. The controller is uniform in the
source, region depth, number of messages, and all their reply lengths. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.GroundFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames
open Suspend (One Run)

theorem played (R:Routine) (region self M W K S F d:ℕ) (origin:Word) (a:Dialogue U) (value:Key U→Word)
    (uses:a.Uses value)
    (act:∀j (_hj:j<a.count),let m:=Suspend.move origin a j;One R M W K (enter self (pair origin (a.cur j))) (event region self m))
    (restore:∀j (_hj:j+1<a.count),let m:=Suspend.move origin a j;let reply:=value m.op.key
      One R M W S (back self (pair origin m.op.value) reply) (.advance (enter self (pair origin (continued m.op.value reply)))))
    (child:∀j (_hj:j+1<a.count),let m:=Suspend.move origin a j;Run R M W F d (enter region m.request) (value m.op.key)):
    Run R M W (a.count*(K+S+F)) (d+1) (enter self (pair origin (began a.source))) a.reply:=by
  let charge:=K+S+F
  have rest (j b:ℕ) (remain:a.count-j=b) (live:j<a.count):
      Run R M W (b*charge) (d+1) (enter self (pair origin (a.cur j))) a.reply:=by
    induction b generalizing j with
    | zero=>omega
    | succ b ih=>
      let m:=Suspend.move origin a j;let answer:=value m.op.key
      have action:=act j live
      by_cases last:j+1=a.count
      · have flag:m.op.finish=true:=(a.status j live).trans (decide_eq_true last)
        have fin:m.op.value=a.reply:=by
          change (a.op j).value=a.reply;rw [show j=a.count-1 by omega,a.last]
        have output:event region self m=.complete a.reply:=by rw [event,if_pos flag,fin]
        change One R M W K _ (event region self m) at action;rw [output] at action
        have length:b=0:=by omega
        subst b;exact (Suspend.done action).weaken (by simp only [Nat.zero_add,Nat.one_mul];dsimp only [charge];omega) (Nat.zero_le _)
      · have more:j+1<a.count:=by omega
        have flag:m.op.finish=false:=(a.status j live).trans (decide_eq_false last)
        have push_:event region self m=.descend (enter region m.request) (Frames.save self (pair origin m.op.value)):=if_neg (Bool.eq_false_iff.mp flag)
        change One R M W K _ (event region self m) at action;rw [push_] at action
        have back:=restore j more;have inside:=child j more
        have next:=ih (j+1) (by omega) more
        rw [uses j more] at next
        have joined:=Suspend.descend action inside (Suspend.advance back next)
        refine joined.weaken ?_ (max_le le_rfl le_rfl)
        rw [Nat.succ_mul];dsimp only [charge];omega
  have result:=rest 0 a.count (Nat.sub_zero _) a.positive
  rw [a.first] at result;exact result

end Paper7.RegionHierarchy.Deployment.Demand.GroundFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.GroundFrames.played
