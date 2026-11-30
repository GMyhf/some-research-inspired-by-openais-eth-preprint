import Paper7.NativeBarrierRetainedRows
import Paper7.FinitePrecisionSelectedRecurrence

namespace Paper7.NativeBarrier
open FinitePrecision NativeNetwork NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I J R:Type} [Fintype I] [Fintype J] [CommRing R]
variable (T:(I→Bool)→R) (row:I⊕J→Bool→R) (pin:J→Bool)
variable {a B d r n:ℕ} (F:Packing (star T row pin) a B) (O:Ownership F d r)
variable (s:Symbols B r) (small:d<a) (t:Word (a+1)) (z:R)

theorem actual_child_rows (β:Address s d n) (g:Fin r):
    contraction (SelectedRecurrence.childNet s small t z F O β g)=
      ∑x:ColBits O.tiles g,retainedCol F O g x*
        ∑y:RowBits O.tiles g,(∏p,∏i,unaryRow T row pin F O g p i (y p i))*
          ∏p,entry O.tiles s small t z β p g (y p,fun j=>x p j.1 j.2):=by
  rw [SelectedRecurrence.child_value,value,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [inherited,retained_unary,packetBits]
  ring

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrier.actual_child_rows
