import Paper7.NormalBarrierSourceWindow
import Paper7.AlgebraPermissionExposedGreedyGeometry
import Paper7.AlgebraPermissionExposedRun
import Paper7.GlobalParityHamiltonianPermission

/-! The parity is the bottom bit of the full high-precision reflected return
at the prescribed numerical successor, zero probe, core group and zero mode. -/
noncomputable section
namespace Paper7.GlobalParityNativeAddress
open DefinitionalCNF CNFCloning SourceFormula SourceHost NativeNetwork SourceSeats ExposureSeats PermissionExposedGeometry
open NormalBarrier.ExposedSupport
open scoped Classical
variable {V:Type} [Fintype V] (F:CNF V) (g:Geometry F) (pol:ExposureSeats.Units g.slot→Bool)
def word (depth w:ℕ):FinitePrecision.Word (w+1):=contraction (physical (n:=depth) (sideOwner F) g.l g.c g.slot g.good g.load
  (physicalTable F (fun _ _=>(1:FinitePrecision.Word (w+1)))) pol 0)
theorem bottom (depth w:ℕ):(word F g pol depth w).val%2=Nat.card {x//Holds F x}%2:=by
  let W:=FinitePrecision.Word (w+1);let C:=Nat.card {x//Holds F x}
  let T:=physicalTable F (fun _ _=>(1:W))
  have nc:contraction (subdivide (sideOwner F) T)=(C:W):=by
    rw [subdivision,show original (sideOwner F) T=CNFPortNetwork.contraction F (fun _ _=>(1:W)) from tensor_value ..,
      CNFPortNetwork.models_sum];simp [C,Nat.card_eq_fintype_card]
  have dv:2∣2^(w+1):=by rw [pow_succ];exact dvd_mul_left .. 
  let ψ:W→+*ZMod 2:=ZMod.castHom dv _
  have two:(2:ZMod 2)=0:=by decide
  have h:=return_window (n:=depth) (sideOwner F) g.l g.c g.slot g.good g.load T pol 0 g.core ψ (TruncatedProbeMenu.reduce (w+1))
    (show (2:ZMod 2)^(k F+2+1)=0 by rw [two];exact zero_pow (Nat.succ_ne_zero _)) 0
  rw [if_pos rfl,nc,map_natCast] at h
  let v:=word F g pol depth w
  have read:ψ v=(C:ZMod 2):=h
  have raw:((v.val:ℕ):ZMod 2)=(C:ZMod 2):=by
    calc ((v.val:ℕ):ZMod 2)=ψ (v.val:W):=(map_natCast ..).symm
         _=ψ v:=congrArg ψ (ZMod.natCast_zmod_val v)
         _=_:=read
  simpa only [ZMod.val_natCast] using congrArg ZMod.val raw
theorem original (depth p H dt:ℕ):(word F g pol depth (PermissionExposedRun.precision F p H dt - 1)).val%2=Nat.card {x//Holds F x}%2:=
  bottom F g pol .. 
theorem width (p H dt:ℕ):PermissionExposedRun.precision F p H dt-1+1=PermissionExposedRun.precision F p H dt:=by
  have pos:0<PermissionExposedRun.total F:=(show 0<9 by decide).trans_le (room F)
  unfold PermissionExposedRun.precision
  have a:=Nat.mul_pos (show 0<8 by decide) pos
  have b:=Nat.mul_pos a (show 0<k F+2+1 by omega);omega
#print axioms bottom
end Paper7.GlobalParityNativeAddress
end
