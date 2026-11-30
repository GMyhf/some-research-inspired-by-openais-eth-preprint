import Paper7.AlgebraPermissionHeavyQuads
import Paper7.AlgebraPermissionSwitchGrowth

/-! The concrete printed MAIN and D word schedules supply the room used
by the adaptive single-route heavy-signature construction. -/
namespace Paper7.PermissionHeavySchedule

open Finset Filter TwoPrinted PermissionHeavyQuads PermissionSchedule PermissionSwitchGrowth
open scoped Topology

theorem room {N W:ℕ} (large:1024≤N.sqrt) (wp:0<W) (earlier:N.sqrt≤256*(N/(128*W))) :
    480*W≤N-1 ∧ N.sqrt≤2048*number N W := by
  let j:=N/(128*W)
  have four:4≤j:=by dsimp [j];omega
  have old:128*W*j≤N:=Nat.mul_div_le .. 
  have size:=Nat.mul_le_mul_left (128*W) four
  have exact_:480*W≤N-1:=by nlinarith only [size,old,wp,Nat.sub_add_cancel (show 1≤N by omega)]
  have good:=(parameters wp exact_).2.2.1
  have take:j≤8*number N W:=by
    apply Nat.le_of_mul_le_mul_left (c:=128*W) _ (by positivity)
    nlinarith only [old,good,Nat.zero_le (W*number N W)]
  exact ⟨exact_,by change N.sqrt≤256*j at earlier;omega⟩

theorem printed : ∀ᶠN:ℕ in atTop,∀(root:Fin N) (seed:Pins N→Bool),
    let M:=mainSize (PermissionSchedule.n root)
    let D:=appendixSize (PermissionSchedule.size root seed)
    (480*M≤N-1 ∧ N.sqrt≤2048*number N M) ∧ (480*D≤N-1 ∧ N.sqrt≤2048*number N D) := by
  filter_upwards [PermissionSwitchGrowth.original,eventually_ge_atTop (1024^2)] with N h n
  have big:1024≤N.sqrt:=Nat.le_sqrt'.mpr n
  intro root seed
  have sizes:=h root seed
  dsimp only at sizes
  have mp:0<mainSize (PermissionSchedule.n root):=pow_pos (by have:=sizes.1;change 0<mainGroups _;omega) _
  have dp:0<appendixSize (PermissionSchedule.size root seed):=Nat.pow_pos (by decide)
  exact ⟨room big mp sizes.2.2.2.2.2.2.1,room big dp sizes.2.2.2.2.2.2.2.2⟩

#print axioms room
#print axioms printed
end Paper7.PermissionHeavySchedule
