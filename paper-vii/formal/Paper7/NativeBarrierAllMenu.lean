import Paper7.NativeBarrierOtherChild
import Paper7.NativeBarrierCompleteModes

namespace Paper7.NativeBarrierHost
open NativeBarrier NativeBarrierSeats NativeNetwork NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I R:Type} [Fintype I] [CommRing R] {k r b n:ℕ}
variable (γ:SourceSeats.Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool) (T:(I→Bool)→R)
variable (d:Fin (k+1))
local notation "F"=>packing γ copies switch T
local notation "O"=>groups γ copies switch T d
local notation "S"=>NativeBarrierSeats.symbols (b:=b) (r:=r) d

theorem distinguished_child (t:FinitePrecision.Word (k+2)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (nil:(2:R)^(n+1)=0) (active:Active d.val t):
    contraction (SelectedRecurrence.childNet S d.isLt t z F O (ZeroMode.empty S d.val n) (γ d))=
      deformation (F).P (leftValue F) (rightValue F) (weights (F).P t z):=by
  rw [actual_zero_product γ copies switch T d t z φ nil active]
  symm
  apply prod_eq_single (γ d)
  · intro g _ ne
    exact other_zero_child γ copies switch T d t z g ne
  · simp

theorem whole_child_menu (t:FinitePrecision.Word (k+2)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (nil:(2:R)^(n+1)=0) (active:Active d.val t)
    (β:Address S d.val n) (g:Fin r):
    contraction (SelectedRecurrence.childNet S d.isLt t z F O β g)=
      if incident d β g then 0 else if g=γ d then
        deformation (F).P (leftValue F) (rightValue F) (weights (F).P t z) else 1:=by
  rw [addressed_child]
  by_cases hit:incident d β g
  · rw [if_pos hit,if_pos hit]
  · rw [if_neg hit,if_neg hit]
    by_cases same:g=γ d
    · subst g
      rw [if_pos rfl]
      exact distinguished_child γ copies switch T d t z φ nil active
    · rw [if_neg same]
      exact other_zero_child γ copies switch T d t z g same

end Paper7.NativeBarrierHost

namespace Paper7.NativeBarrier
open NativeBarrierHost NativeBarrierSeats NativeNetwork NativePackets NativeBarrierCarry
attribute [local instance] Classical.propDecidable
variable {R:Type} [CommRing R] {h k r b n:ℕ}
variable (γ:SourceSeats.Word (k+1) r) (copies:Ports h↪Fin b) (switch:Ports h→Bool) (d:Fin (k+1))
local notation "F"=>packing γ copies switch (table R h)
local notation "O"=>groups γ copies switch (table R h) d
local notation "S"=>NativeBarrierSeats.symbols (b:=b) (r:=r) d

theorem addressed_carry (t:FinitePrecision.Word (k+2)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (nil:(2:R)^(n+1)=0) (active:ModeLabels.Active d.val t)
    (β:SelectedRows.Address S d.val n) (g:Fin r):
    contraction (SelectedRecurrence.childNet S d.isLt t z F O β g)=
      if incident d β g then 0 else if g=γ d then
        output (CanonicalLift.a h:R) (run h (probePairs γ copies switch (weights (F).P t z))) else 1:=by
  rw [whole_child_menu γ copies switch (table R h) d t z φ nil active,every_probe]

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrierHost.whole_child_menu
#print axioms Paper7.NativeBarrier.addressed_carry
