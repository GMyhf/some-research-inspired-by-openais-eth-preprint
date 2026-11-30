import Paper7.NativeBarrierRootNumbers

/-! The complete parent header is constructed from the original size
and switches, and is connected to the actual full root reconstruction. -/
noncomputable section
namespace Paper7.NativeBarrierFamily.Source
open NativeBarrierRecovery NativeBarrier NativeBarrierGeometry
open NativeDfsControl.Files NativeDfsLagrange.Original

theorem coordinate_count (i:Input_):(root i.1 i.2).C=4*logarithm i.1.h:=by
  change 1*(NativeDfsLagrange.Original.n0 (i.1.h^2)+1)=_
  rw [one_mul,←dim]
  unfold PermissionModulusSchedule.degree PermissionModulusSchedule.log_
    PermissionModulusSchedule.edges logarithm
  rw [max_eq_right (show 2 ≤ (i.1.h)^2 by have h:=i.1.large;nlinarith)]

def params (i:Input_):Fin 7→ℕ:=
  ![mass i.1.h,packet i.1.h,exponent i.1.h,i.1.u,
    NativeMesh.height (mass i.1.h) i.1.u,precision i.1.h,4*logarithm i.1.h]

theorem parent_params (i:Input_):(root i.1 i.2).parent.params=params i:=by
  funext j
  fin_cases j
  · exact root_mass i.1 i.2
  · change 2^(i.1.k+1)=packet i.1.h
    rw [i.1.k_value]
    rfl
  · exact i.1.k_value
  · rfl
  · change NativeMesh.height (root i.1 i.2).M i.1.u=NativeMesh.height (mass i.1.h) i.1.u
    rw [root_mass]
  · rfl
  · exact coordinate_count i

end Paper7.NativeBarrierFamily.Source
#print axioms Paper7.NativeBarrierFamily.Source.parent_params
