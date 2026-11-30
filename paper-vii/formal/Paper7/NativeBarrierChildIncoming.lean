import Paper7.NativeBarrierModeSeats
import Paper7.NativeBarrierModeGroup
import Paper7.NativeBarrierChildRows
import Paper7.FinitePrecisionOnlyZero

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

theorem crossed_unary (g:Fin r) (p:Fin (pages (k+1) r b)) (i:Fin ((O).tiles.rows p g))
    (v:Target S p g d.val n) (bit:Bool):
    unaryRow T (row γ copies switch) (pins γ copies switch) F O g p i bit=1:=by
  change row γ copies switch ((seating γ copies).symm
    (page (k+1) r b p,(O).tiles.rowAt p ⟨g,i⟩)) bit=1
  exact crossed_row γ copies switch d p _ g n v bit

theorem incoming_child (t:FinitePrecision.Word (k+2)) (z:R) (β:Address S d.val n)
    (g:Fin r) (p:Fin (pages (k+1) r b)) (positive:β p g≠0):
    contraction (SelectedRecurrence.childNet S d.isLt t z F O β g)=0:=by
  rw [actual_child_rows]
  apply sum_eq_zero
  intro x _
  rw [NativeBarrierMode.incoming_zero (O).tiles S d.isLt t z β g
    (unaryRow T (row γ copies switch) (pins γ copies switch) F O g) x
    (fun p i v bit=>crossed_unary γ copies switch T d g p i v bit) p positive,mul_zero]

theorem all_positive_products (t:FinitePrecision.Word (k+2)) (z:R)
    (β:NativePacketSum.Pick (SelectedPacket.Modes S d.val n) (wires (F).P))
    (nonzero:β≠ZeroMode.zeroPick F S):
    (∏g,contraction (SelectedRecurrence.childNet S d.isLt t z F O (fromPick S β) g))=0:=by
  obtain ⟨⟨p,g⟩,non⟩:∃b,(β b).val≠0:=by
    by_contra! zero
    exact nonzero (funext (fun i=>Subtype.ext (zero i)))
  apply prod_eq_zero (mem_univ g)
  exact incoming_child γ copies switch T d t z (fromPick S β) g p non

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.incoming_child
#print axioms Paper7.NativeBarrierHost.all_positive_products
