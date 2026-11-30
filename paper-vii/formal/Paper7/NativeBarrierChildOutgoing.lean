import Paper7.NativeBarrierCrossFree
import Paper7.NativeBarrierRetainedPins
import Paper7.NativeBarrierChildIncoming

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

theorem retained_cross_zero (g:Fin r) (x:ColBits (O).tiles g) (nz:retainedCol F O g x≠0)
    (p:Fin (pages (k+1) r b)) (h:Fin r) (v:Target S p h d.val n)
    (tile:Tile d.val) (j:Fin ((O).tiles.cols p g tile)):x p tile j=false:=by
  obtain ⟨u,seat⟩:=crossed_free γ copies d p ((O).tiles.colAt p ⟨g,tile,j⟩) h v
  change (F).colWire ⟨p,(O).tiles.colAt p ⟨g,tile,j⟩⟩=.inr (.inr u) at seat
  have own:=(O).col_in p g tile j
  rw [seat] at own
  have pin:=retained_pin T (row γ copies switch) (pins γ copies switch) F O g x nz (.inr u) own
  have same:=col_physical F O g x p tile j
  rw [seat] at same
  exact same.symm.trans pin

theorem retained_measurement_zero (g:Fin r) (x:ColBits (O).tiles g) (nz:retainedCol F O g x≠0)
    (p:Fin (pages (k+1) r b)) (h:Fin r) (v:Target S p h d.val n):
    measurement (O).tiles (R:=R) p g v.1.val v.2.val (fun j=>x p j.1 j.2)=0:=by
  unfold measurement
  apply sum_eq_zero
  intro j _
  dsimp only
  rw [retained_cross_zero γ copies switch T d g x nz p h v]
  simp only [bitR,Bool.false_eq_true,if_false,mul_zero]

theorem outgoing_child (t:FinitePrecision.Word (k+2)) (z:R) (β:Address S d.val n)
    (g h:Fin r) (p:Fin (pages (k+1) r b)) (v:Target S p h d.val n)
    (source:src S p v.1.val=g) (positive:(β p h) v≠0):
    contraction (SelectedRecurrence.childNet S d.isLt t z F O β g)=0:=by
  rw [SelectedRecurrence.child_value,value]
  apply sum_eq_zero
  intro X _
  by_cases zero:retainedCol F O g X.2=0
  · simp only [inherited,zero,mul_zero,zero_mul]
  · have powers:sourcePowers (R:=R) (O).tiles S β p g (packetBits (O).tiles g X p)=0:=by
      unfold sourcePowers
      apply prod_eq_zero (mem_univ h)
      apply prod_eq_zero (mem_univ v)
      rw [if_pos source]
      change measurement (O).tiles p g v.1.val v.2.val (fun j=>X.2 p j.1 j.2)^((β p h) v)=0
      rw [retained_measurement_zero γ copies switch T d g X.2 zero p h v,zero_pow positive]
    have block:entry (O).tiles S d.isLt t z β p g (packetBits (O).tiles g X p)=0:=by
      rw [entry,powers,mul_zero]
    have product:(∏q,entry (O).tiles S d.isLt t z β q g (packetBits (O).tiles g X q))=0:=
      prod_eq_zero (mem_univ p) block
    rw [product,mul_zero]

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.retained_cross_zero
#print axioms Paper7.NativeBarrierHost.outgoing_child
