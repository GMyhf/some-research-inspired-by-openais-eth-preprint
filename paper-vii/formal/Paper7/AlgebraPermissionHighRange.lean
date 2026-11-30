import Paper7.AlgebraPermissionHighMinor
import Paper7.AlgebraPermissionHighSchedule

/-! The sufficiently-large threshold depends only on the positive
slack, uniformly over every cut, readout bit and replicated input copy. -/
namespace Paper7.PermissionHighRange
open Filter PermissionBalancedFour PermissionHighMinor
open scoped Topology

theorem original (ε:ℝ)(pos:0<ε):∀ᶠ N:ℕ in atTop,∀(C:Fin N×Fin N→Bool)(root:Fin N)
    (K:ℕ)(copy:Fin K)(j:ℕ),Balanced C→(j:ℝ)≤(5/6-ε)*N→Good C root copy j:=by
  filter_upwards [PermissionHighSchedule.room ε pos,eventually_ge_atTop 2] with n room large
  intro C root K copy j bal range_
  apply PermissionHighMinor.original C root copy large bal
  by_cases no:j=0
  · exact Or.inl no
  · exact Or.inr (room j (by omega) range_)

#print axioms original
end Paper7.PermissionHighRange
