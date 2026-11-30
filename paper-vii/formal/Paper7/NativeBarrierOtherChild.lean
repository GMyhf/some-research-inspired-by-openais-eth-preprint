import Paper7.NativeBarrierOtherRows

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

theorem other_empty_column (g:Fin r) (other:g≠γ d):
    retainedCol F O g (fun _ _ _=>false)=1:=by
  unfold retainedCol
  apply prod_eq_one
  intro w _
  obtain ⟨u,eq⟩:=other_column γ copies d g other w.val w.property
  have own:(O).cg (.inr (.inr u))=g:=eq ▸ w.property
  have fixed:colEmbed F O g (fun _ _ _=>false) (.inr (.inr u))=false:=by
    obtain ⟨p,h,tile,j,edge⟩:=col_rep F O (.inr (.inr u))
    have group:h=g:=((O).col_in p h tile j).symm.trans (by rw [←edge];exact own)
    subst h
    rw [edge,col_physical]
  rw [eq]
  change (if colEmbed F O g (fun _ _ _=>false) (.inr (.inr u))=false then (1:R) else 0)=1
  rw [fixed,if_pos rfl]

theorem other_zero_child (t:FinitePrecision.Word (k+2)) (z:R) (g:Fin r) (other:g≠γ d):
    contraction (SelectedRecurrence.childNet S d.isLt t z F O (ZeroMode.empty S d.val n) g)=1:=by
  have unary:unaryRow T (row γ copies switch) (pins γ copies switch) F O g=(fun _ _ _=>1):=by
    funext p i bit
    exact other_unary γ copies switch T d g other p i bit
  have rowSum (x:ColBits (O).tiles g):
      (∑y:RowBits (O).tiles g,(∏p:Fin (pages (k+1) r b),∏_i:Fin ((O).tiles.rows p g),(1:R))*
        ∏p,entry (O).tiles S d.isLt t z (ZeroMode.empty S d.val n) p g (y p,fun j=>x p j.1 j.2))=1:=by
    rw [NativeBarrierMode.group_rows (O).tiles S d.isLt t z (ZeroMode.empty S d.val n) g
      (fun _ _ _=>1) x (fun _ _ _ _=>rfl)]
    simp [ZeroMode.empty,NativeBarrier.blend,sourcePowers]
  rw [actual_child_rows]
  simp only [unary,rowSum,mul_one]
  rw [sum_eq_single (fun _ _ _=>false)]
  · exact other_empty_column γ copies switch T d g other
  · intro x _ ne
    by_contra nz
    exact ne (other_columns_zero γ copies switch T d g other x nz)
  · simp

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.other_zero_child
