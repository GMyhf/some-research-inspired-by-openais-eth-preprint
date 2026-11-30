import Paper7.NativeBarrierChildOutgoing
import Paper7.NativeBarrierNoIncident

namespace Paper7.NativeBarrierHost
open NativeBarrier NativeBarrierSeats NativeNetwork NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket
attribute [local instance] Classical.propDecidable
variable {I R:Type} [Fintype I] [CommRing R] {k r b n:ℕ}
variable (γ:SourceSeats.Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool) (T:(I→Bool)→R)
variable (d:Fin (k+1))
local notation "F"=>packing γ copies switch T
local notation "O"=>groups γ copies switch T d
local notation "S"=>NativeBarrierSeats.symbols (b:=b) (r:=r) d

def incident (β:Address S d.val n) (g:Fin r):Prop:=
  (∃p,β p g≠0) ∨ ∃ (p:Fin (pages (k+1) r b)) (h:Fin r) (v:Target S p h d.val n),
    src S p v.1.val=g∧(β p h) v≠0

theorem addressed_child (t:FinitePrecision.Word (k+2)) (z:R) (β:Address S d.val n) (g:Fin r):
    contraction (SelectedRecurrence.childNet S d.isLt t z F O β g)=
      if incident d β g then 0 else
        contraction (SelectedRecurrence.childNet S d.isLt t z F O (ZeroMode.empty S d.val n) g):=by
  by_cases hit:incident d β g
  · rw [if_pos hit]
    rcases hit with ⟨p,positive⟩|⟨p,h,v,source,positive⟩
    · exact incoming_child γ copies switch T d t z β g p positive
    · exact outgoing_child γ copies switch T d t z β g h p v source positive
  · rw [if_neg hit]
    apply NativeBarrierMode.no_incident_child S d.isLt t z F O β g
    · intro p
      by_contra bad
      exact hit (.inl ⟨p,bad⟩)
    · intro p h v source
      by_contra bad
      exact hit (.inr ⟨p,h,v,source,bad⟩)

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.addressed_child
