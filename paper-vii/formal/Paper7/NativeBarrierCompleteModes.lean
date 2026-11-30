import Paper7.NativeBarrierChildIncoming
import Paper7.NativeBarrierProbeCarry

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

theorem actual_zero_product (t:FinitePrecision.Word (k+2)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (nil:(2:R)^(n+1)=0) (active:Active d.val t):
    deformation (F).P (leftValue F) (rightValue F) (weights (F).P t z)=
      ∏g,contraction (SelectedRecurrence.childNet S d.isLt t z F O (ZeroMode.empty S d.val n) g):=by
  rw [SelectedRecurrence.actual_children (n:=n) S d.isLt t z F O φ nil (NativeBarrierSeats.printed d) active,
    sum_eq_single (ZeroMode.zeroPick F S)]
  · have pass:NativePacketSum.totalDegreeOf (ZeroMode.zeroPick (d:=d.val) (n:=n) F S)≤wires (F).P ∧
        SelectedRecurrence.weight S (fromPick S (ZeroMode.zeroPick (d:=d.val) (n:=n) F S))<n+1:=by
      simp [ZeroMode.zeroPick,NativePacketSum.totalDegreeOf,SelectedRecurrence.weight,localWeight,fromPick,ModeChoices.weight]
    rw [if_pos pass]
    rfl
  · intro β _ ne
    split
    · exact all_positive_products γ copies switch T d t z β ne
    · rfl
  · simp

end Paper7.NativeBarrierHost

namespace Paper7.NativeBarrier
open NativeBarrierHost NativeBarrierSeats NativeNetwork NativePackets NativeBarrierCarry
variable {R:Type} [CommRing R] {h k r b n:ℕ}
variable (γ:SourceSeats.Word (k+1) r) (copies:Ports h↪Fin b) (switch:Ports h→Bool) (d:Fin (k+1))
local notation "F"=>packing γ copies switch (table R h)
local notation "O"=>groups γ copies switch (table R h) d
local notation "S"=>NativeBarrierSeats.symbols (b:=b) (r:=r) d

theorem mode_carry (t:FinitePrecision.Word (k+2)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (nil:(2:R)^(n+1)=0) (active:ModeLabels.Active d.val t):
    (∏g,contraction (SelectedRecurrence.childNet S d.isLt t z F O (ZeroMode.empty S d.val n) g))=
      output (CanonicalLift.a h:R) (run h (probePairs γ copies switch (weights (F).P t z))):=by
  rw [←actual_zero_product γ copies switch (table R h) d t z φ nil active]
  exact every_probe γ copies switch t z

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrierHost.actual_zero_product
#print axioms Paper7.NativeBarrier.mode_carry
