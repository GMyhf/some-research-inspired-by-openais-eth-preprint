import Paper7.OrdinaryMenuLinearNamedSource

/-! The four quoted exponents are integer quotients without loss to
rounding. Their growth bounds use the measured clause count and declared
variable count of the respective literal file on each sign input. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.PrecisionSizes
open DefinitionalCNF OrdinaryPermissions OrdinaryMenuThreshold.CountSchedule Boundary.Scheduled
variable {X:Type} [Fintype X] [DecidableEq X] (s:Source X)
private theorem exact_power (k e:ℕ) (room:e≤k-2):SourceSchedule.physical k/2^e*2^e=SourceSchedule.physical k:=by
  change 3*2^(k-2)/2^e*2^e=3*2^(k-2)
  exact Nat.div_mul_cancel ((pow_dvd_pow (2:ℕ) room).trans (dvd_mul_left _ _))
private theorem available:14+s.dim_≤s.level_-2 ∧ 10≤s.level_-2:=by
  have h:=s.active
  change 0<2*(s.level_/131072) at h
  change 14+2*(s.level_/131072)≤s.level_-2 ∧ 10≤s.level_-2
  omega
local notation "mass₀" => SourceSchedule.physical s.level_
local notation "slots₀" => 2^s.dim_

theorem boundary_exact:mass₀/(4*64^2*slots₀)*(4*64^2*slots₀)=mass₀ ∧
    mass₀/(4*slots₀)*(4*slots₀)=mass₀:=by
  have group_:4*64^2*slots₀=2^(14+s.dim_):=by rw [pow_add];norm_num
  have full_:4*slots₀=2^(2+s.dim_):=by rw [pow_add];norm_num
  rw [group_,full_]
  exact ⟨exact_power _ _ (available s).1,exact_power _ _ (by have h:=(available s).1;omega)⟩

theorem linear_exact:mass₀/(16*64)*(16*64)=mass₀ ∧ mass₀/16*16=mass₀:=
  ⟨exact_power _ 10 (available s).2,exact_power _ 4 (by have h:=(available s).2;omega)⟩

variable (G:CNF X) (eq_:incidences s.F=incidences G)
include eq_ in
theorem literal_rates:
    size (s.originalFile G)≤8*64^2*slots₀*(mass₀/(4*64^2*slots₀)) ∧
    size (s.originalFile G)≤8*slots₀*(mass₀/(4*slots₀)) ∧
    size (LinearSource.file s G)≤32*64*(mass₀/(16*64)) ∧
    size (LinearSource.file s G)≤32*(mass₀/16):=by
  have pos:=(s.literal_bounds G eq_).2.2.1
  have lin:=(LinearSource.linear_size s G eq_).2.2.1
  obtain ⟨child,full⟩:=boundary_exact s
  obtain ⟨small,whole⟩:=linear_exact s
  refine ⟨pos.trans_eq ?_,pos.trans_eq ?_,lin.trans_eq ?_,lin.trans_eq ?_⟩
  · calc 2*mass₀=2*(mass₀/(4*64^2*slots₀)*(4*64^2*slots₀)):=congrArg (2*·) child.symm
         _= _:=by ring
  · calc 2*mass₀=2*(mass₀/(4*slots₀)*(4*slots₀)):=congrArg (2*·) full.symm
         _= _:=by ring
  · omega
  · omega
end Paper7.OrdinaryMenuPublic.PrecisionSizes
#print axioms Paper7.OrdinaryMenuPublic.PrecisionSizes.boundary_exact
#print axioms Paper7.OrdinaryMenuPublic.PrecisionSizes.linear_exact
#print axioms Paper7.OrdinaryMenuPublic.PrecisionSizes.literal_rates
