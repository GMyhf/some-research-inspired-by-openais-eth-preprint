import Paper7.AlgebraPermissionHighBit
import Paper7.AlgebraPermissionBalancedFour
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The exact vertex allowance holds uniformly below five sixths of the
physical order with any fixed positive real slack. -/
namespace Paper7.PermissionHighSchedule
open Filter Asymptotics Real PermissionHighBit PermissionBalancedFour
open scoped Topology

theorem slack (ε:ℝ)(pos:0<ε):∀ᶠ N:ℕ in atTop, (6:ℝ)+4*Nat.log 2 N≤ε*N:=by
  have nat_:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have coeff:0<ε*Real.log 2/8:=by positivity
  obtain ⟨M,hm⟩:=exists_nat_ge (12/ε)
  filter_upwards [(Real.isLittleO_log_id_atTop.comp_tendsto nat_).bound coeff,eventually_ge_atTop M,eventually_ge_atTop 1] with n l m one
  have nonnegative:0≤Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast one)
  have bound:Real.log (n:ℝ)≤(ε*Real.log 2/8)*(n:ℝ):=by
    change ‖Real.log (n:ℝ)‖≤_ * ‖(n:ℝ)‖ at l
    simpa only [norm_of_nonneg nonnegative,norm_of_nonneg (Nat.cast_nonneg _)] using l
  have count:(Nat.log 2 n:ℝ)≤Real.log (n:ℝ)/Real.log 2:=Real.natLog_le_logb n 2
  have log2:0<Real.log 2:=Real.log_pos (by norm_num)
  have bound':Real.log (n:ℝ)/Real.log 2≤ε*(n:ℝ)/8:=(div_le_iff₀ log2).mpr (by linarith only [bound])
  have nlarge:12/ε≤(n:ℝ):=hm.trans (by exact_mod_cast m)
  have slack_:= (div_le_iff₀ pos).mp nlarge
  linarith only [count.trans bound',slack_]

theorem room (ε:ℝ)(pos:0<ε):∀ᶠ N:ℕ in atTop,∀j:ℕ,1≤j→(j:ℝ)≤(5/6-ε)*N→j+2+4*ones j≤N-4*quota N:=by
  filter_upwards [slack ε pos] with n bound
  intro j positive range_
  have q:24*quota n≤n:=by unfold quota;omega
  have qr:(24:ℝ)*quota n≤(n:ℝ):=by exact_mod_cast q
  have nj:j≤n:=by
    have rn:(j:ℝ)≤(n:ℝ):=range_.trans ((mul_le_mul_of_nonneg_right (show 5/6-ε≤1 by linarith) (Nat.cast_nonneg n)).trans_eq (one_mul _))
    exact_mod_cast rn
  have pp:= (logarithmic j positive).trans (Nat.add_le_add_right (Nat.log_mono_right (b:=2) nj) 1)
  have realp:(ones j:ℝ)≤(Nat.log 2 n:ℝ)+1:=by exact_mod_cast pp
  have total:(j:ℝ)+2+4*ones j+4*quota n≤(n:ℝ):=by linarith only [range_,bound,qr,realp]
  have integer:j+2+4*ones j+4*quota n≤n:=by exact_mod_cast total
  omega

#print axioms slack
#print axioms room
end Paper7.PermissionHighSchedule
